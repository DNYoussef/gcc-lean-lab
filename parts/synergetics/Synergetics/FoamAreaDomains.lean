import Synergetics.FoamAreaVolume

/-!
# Areas of the plane domains for the Kelvin face charts

Use the unit square for each axis face. Project a diagonal face onto two
coordinates, obtaining a side-two square with two right triangles removed.
The area identities below use Lebesgue measure and include the boundary.
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open MeasureTheory Set
noncomputable section

abbrev Plane := Fin 2 → ℝ

def box (t : ℝ) : Set Plane := Icc 0 (fun _ => t)

def hexDomain : Set Plane := box 2 ∩ {x | 1 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 3}

private def tri : Set Plane := box 1 ∩ {x | x 0 + x 1 ≤ 1}

private def flip (t : ℝ) (x : Plane) : Plane := (fun _ => t) - x

private theorem flip_measure (t : ℝ) :
    volume.real ((flip t) ⁻¹' tri) = volume.real tri := by
  have hm : MeasurableSet tri := measurableSet_Icc.inter
    (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const).measurableSet
  rw [measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  exact (reflection_preserves (n := 2) (fun _ => t)).measure_preimage hm.nullMeasurableSet

private theorem tri_meas : MeasurableSet tri :=
  measurableSet_Icc.inter
    (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const).measurableSet

private theorem flip_meas (t : ℝ) : MeasurableSet ((flip t) ⁻¹' tri) :=
  tri_meas.preimage (reflection_preserves (n := 2) (fun _ => t)).measurable

theorem box_iff (a : ℝ) (x : Plane) :
    x ∈ box a ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ a ∧ x 1 ≤ a := by
  simp [box, Pi.le_def, Fin.forall_fin_two, and_assoc]

private theorem tri_iff (x : Plane) :
    x ∈ tri ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  rw [tri, mem_inter_iff, box_iff, mem_setOf_eq]
  constructor
  · rintro ⟨⟨a,b,_⟩,c⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b,by linarith,by linarith⟩,c⟩

private theorem line_null (a : ℝ) :
    volume {x : Plane | x 0 + x 1 = a} = 0 := by
  let f : Plane →ₗ[ℝ] ℝ := (LinearMap.proj (0:Fin 2) : Plane →ₗ[ℝ] ℝ) + (LinearMap.proj (1:Fin 2) : Plane →ₗ[ℝ] ℝ)
  have h : LinearMap.ker f ≠ ⊤ := by
    intro e
    have hc := congrArg (fun g : Plane →ₗ[ℝ] ℝ => g ![1,0]) (LinearMap.ker_eq_top.mp e)
    norm_num [f] at hc
  have hz := Measure.addHaar_submodule volume (LinearMap.ker f) h
  rw [← measure_preimage_add volume ![-a,0]] at hz
  apply measure_mono_null _ hz
  intro x hx
  change x 0 + x 1 = a at hx
  change -a + x 0 + (0 + x 1) = 0
  linarith

theorem box_measure (t : ℝ) (ht : 0 ≤ t) : volume.real (box t) = t^2 := by
  have h : (0 : Plane) ≤ (fun _ => t) := fun _ => ht
  rw [box,measureReal_def,Real.volume_Icc_pi_toReal h]
  simp

private theorem tri_measure : volume.real tri = 1/2 := by
  have he : box 1 = tri ∪ (flip 1) ⁻¹' tri := by
    ext x
    rw [box_iff,mem_union,mem_preimage,tri_iff,tri_iff]
    simp only [flip, Pi.sub_apply]
    constructor
    · rintro ⟨a,b,c,d⟩
      rcases le_total (x 0+x 1) 1 with h|h
      · exact Or.inl ⟨a,b,h⟩
      · exact Or.inr ⟨by linarith,by linarith,by linarith⟩
    · rintro (⟨a,b,c⟩|⟨a,b,c⟩) <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hd : AEDisjoint volume tri ((flip 1) ⁻¹' tri) := by
    apply measure_mono_null _ (line_null 1)
    intro x hx
    rw [mem_inter_iff,mem_preimage,tri_iff,tri_iff] at hx
    simp only [flip, Pi.sub_apply] at hx
    rw [mem_setOf_eq]
    linarith [hx.1.2.2, hx.2.2.2]
  have hf : volume (tri ∪ (flip 1) ⁻¹' tri) ≠ ⊤ := by
    rw [← he]
    exact isCompact_Icc.measure_ne_top
  have h := box_measure 1 (by norm_num)
  rw [he, measureReal_union₀ (flip_meas 1).nullMeasurableSet hd
    (measure_ne_top_of_subset subset_union_left hf)
    (measure_ne_top_of_subset subset_union_right hf), flip_measure] at h
  linarith

theorem hexDomain_measure : volume.real hexDomain = 3 := by
  have he : box 2 = hexDomain ∪ (tri ∪ (flip 2) ⁻¹' tri) := by
    ext x
    rw [box_iff, mem_union, mem_union, mem_preimage, tri_iff, tri_iff,
      hexDomain, mem_inter_iff, box_iff, mem_setOf_eq]
    simp only [flip, Pi.sub_apply]
    constructor
    · intro hx
      obtain ⟨a,b,c,d⟩ := hx
      rcases le_total (x 0+x 1) 1 with h|h
      · exact Or.inr (Or.inl ⟨a,b,h⟩)
      rcases le_total (x 0+x 1) 3 with e|e
      · exact Or.inl ⟨⟨a,b,c,d⟩,h,e⟩
      · exact Or.inr (Or.inr ⟨by linarith,by linarith,by linarith⟩)
    · rintro (⟨h,_⟩|⟨a,b,c⟩|⟨a,b,c⟩)
      · exact h
      all_goals exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hd : AEDisjoint volume hexDomain (tri ∪ (flip 2) ⁻¹' tri) := by
    have hz := measure_union_null (line_null 1) (line_null 3)
    apply measure_mono_null _ hz
    intro x hx
    rw [mem_inter_iff, mem_union, mem_preimage, tri_iff, tri_iff,
      hexDomain, mem_inter_iff, mem_setOf_eq] at hx
    simp only [flip, Pi.sub_apply] at hx
    rw [mem_union, mem_setOf_eq, mem_setOf_eq]
    rcases hx with ⟨⟨_,a,b⟩,⟨_,_,c⟩ | ⟨_,_,c⟩⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have ht : Disjoint tri ((flip 2) ⁻¹' tri) := by
    rw [Set.disjoint_left]
    intro x h k
    rw [tri_iff] at h
    rw [mem_preimage,tri_iff] at k
    simp only [flip, Pi.sub_apply] at k
    linarith [h.2.2,k.2.2]
  have hf : volume (hexDomain ∪ (tri ∪ (flip 2) ⁻¹' tri)) ≠ ⊤ := by
    rw [← he]
    exact isCompact_Icc.measure_ne_top
  have hf' := measure_ne_top_of_subset subset_union_right hf
  have h := box_measure 2 (by norm_num)
  rw [he, measureReal_union₀ (tri_meas.union (flip_meas 2)).nullMeasurableSet hd
    (measure_ne_top_of_subset subset_union_left hf) hf',
    measureReal_union ht (flip_meas 2) (measure_ne_top_of_subset subset_union_left hf')
    (measure_ne_top_of_subset subset_union_right hf'), flip_measure, tri_measure] at h
  linarith

end
end Synergetics.Kelvin.Area

