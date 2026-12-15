import CrossMath.FrameMotion

/-!
# Equal shell polynomials, unequal first-order mechanics

Identify two members of the coordinate family with the FCC shell and
the regular icosahedron from the volume proof. The integer checks below
establish the precise edge list used at each endpoint.
-/
noncomputable section
namespace CrossMath.Struts
open Rigidity Synergetics Synergetics.Lattice Icosa Real

def fccVertex : Fin 12 → Site :=
  ![![0,1,1],![0,1,-1],![0,-1,1],![0,-1,-1],
    ![1,1,0],![1,-1,0],![-1,1,0],![-1,-1,0],
    ![1,0,1],![1,0,-1],![-1,0,1],![-1,0,-1]]

def icoLabel : Fin 12 → Vertex :=
  ![.a true true,.a true false,.a false true,.a false false,
    .b true true,.b true false,.b false true,.b false false,
    .c true true,.c true false,.c false true,.c false false]

def vectorEq : Sites 12 3 := embed ∘ fccVertex
def regular : Sites 12 3 := vertex ∘ icoLabel

theorem first_shell : Set.range fccVertex = shell 1 := by
  have hn : (shell 1).ncard = 12 := by rw [shell_count (by decide : 0 < 1)]; norm_num
  have hi : Function.Injective fccVertex := by
    have h : ∀ i j, fccVertex i = fccVertex j → i = j := by decide
    exact fun _ _ => h _ _
  have hb : ∀ i, fccVertex i ∈ shell 1 := by
    simp only [shell, Set.mem_setOf_eq, fcc]
    decide
  refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hb) ?_
    (Set.finite_of_ncard_pos (by rw [hn]; decide))
  rw [hn, ← Set.image_univ, Set.ncard_image_of_injective _ hi]
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

def intSq (a b : Site) : ℤ := (b 0-a 0)^2 + (b 1-a 1)^2 + (b 2-a 2)^2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem all_contacts {i j : Fin 12} (h : i < j) :
    edgeSq (vectorEq i) (vectorEq j) = 1 ↔ ∃ k, unbraced k = (i,j) := by
  have e : ∀ a b : Fin 12, a < b →
      (intSq (fccVertex a) (fccVertex b) = 2 ↔ ∃ k, unbraced k = (a,b)) := by decide
  rw [← e i j h, edgeSq, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), one_mul]
  simp only [vectorEq, Function.comp_apply, embed, intSq]
  norm_cast

theorem all_labels : Function.Bijective icoLabel := by
  have h : (∀ i j, icoLabel i = icoLabel j → i = j) ∧ (∀ v, ∃ i, icoLabel i = v) := by decide
  exact ⟨fun _ _ => h.1 _ _, h.2⟩

def edge (b : Fin 30) : Finset Vertex := {icoLabel (bars b).1,icoLabel (bars b).2}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem all_edges : Finset.univ.image edge = Boundary.edges faceFamily := by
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
theorem fcc_match : vectorEq = rescale (frame 1) (1/2) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vectorEq, fccVertex, embed, rescale, frame, Matrix.cons_val]

set_option maxHeartbeats 1800000 in
theorem ico_match : regular = rescale (frame (2*goldenRatio-1)) (scale/2) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [regular, icoLabel, vertex, pt, rescale, frame, Matrix.cons_val] <;> ring

theorem regular_rigid : SpaceRigid regular bars := by
  rw [ico_match,rescale_rigid_iff _ _ (div_pos scale_pos (by norm_num : (0:ℝ)<2)).ne']
  exact rigid (by linarith [one_lt_gold])

theorem regular_rank :
    Module.finrank ℝ (LinearMap.range (rigidity regular bars)) = 30 ∧
    Module.finrank ℝ (LinearMap.ker (rigidity regular bars)) = 6 :=
  space_isostatic _ _ regular_rigid rfl

theorem ve_flex : ¬ SpaceRigid vectorEq unbraced := by
  intro h; have := space_bar_count _ _ h; omega

theorem ve_braced : SpaceRigid vectorEq bars := by
  rw [fcc_match,rescale_rigid_iff _ _ (by norm_num : (1/2:ℝ) ≠ 0)]
  exact rigid one_pos

theorem ve_internal :
    Module.finrank ℝ ((LinearMap.ker (rigidity vectorEq unbraced)) ⧸
      (LinearMap.range (spaceMotion vectorEq)).comap
        (LinearMap.ker (rigidity vectorEq unbraced)).subtype) = 6 := by
  rw [fcc_match, rescale_spaceMotion _ (by norm_num : (1/2:ℝ) ≠ 0),
    rescale_ker _ _ (by norm_num : (1/2:ℝ) ≠ 0)]
  exact internal one_pos

theorem distinction (k : ℕ) :
    Fintype.card (Shells.Icosa k) = Fintype.card (Shells.VE k) ∧
    relativeVolume Icosa.solid ≠ relativeVolume Solids.ve ∧
    SpaceRigid regular bars ∧ ¬ SpaceRigid vectorEq unbraced ∧ SpaceRigid vectorEq bars :=
  ⟨(Euler.icosa_ve k).1,(Euler.icosa_ve k).2,regular_rigid,ve_flex,ve_braced⟩

/-- All 24 entries use the ordered orientation in the contact test. -/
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
