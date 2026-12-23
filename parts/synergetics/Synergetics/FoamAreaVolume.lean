import Synergetics.FoamArea

/-!
# Exact equal-volume constraint for the flat Kelvin cell

Cut the enclosing cube into its eight octants. In each octant central
reflection interchanges the two pieces cut by a hexagonal face. All
overlaps lie in explicit null hyperplanes. This computes the actual
Lebesgue measure before applying the linear change-of-variables theorem.

The scale-one cell has edge length the square root of two.
For example, (2,1,0) and (2,0,1) are consecutive corners.
The volume formula used in [Baranowski1990], Section 1,
pp. 51 and 53, therefore gives 32.

Here `unitCell_measure` obtains this number by halving the
enclosing cube. The change of variables in `deformed_measure`
uses [MathlibHaar2026], line 300. Singular maps have zero
image volume. The criterion `equal_volume` admits either
orientation and any translation.

References
[Baranowski1990] Jan Baranowski.
Structures of Zeolites.
Structural Topology 16, 1990.

[MathlibHaar2026] The mathlib community.
Mathlib, MeasureTheory/Measure/Lebesgue/EqHaar.lean.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open MeasureTheory Set
noncomputable section

/-- The closed scale-one Kelvin cell in Cartesian coordinates. -/
def unitCell : Set Point := {x | Cell 1 x}

/-- The enclosing cube of side four centered at the origin. -/
def cube : Set Point := Icc (fun _ => -2) (fun _ => 2)

/-- Choose one of two signs independently for each of the three coordinates. -/
abbrev Signs := Fin 3 → Bool

/-- The signed diagonal whose components have magnitude one. -/
def normal (s : Signs) : Point := fun i => if s i then 1 else -1

/-- The part of the cube on the chosen weak side of each coordinate plane. -/
def octant (s : Signs) : Set Point :=
  {x | ∀ i, 0 ≤ normal s i * x i ∧ normal s i * x i ≤ 2}

/-- The part of that octant at signed coordinate sum at most three. -/
def cut (s : Signs) : Set Point := octant s ∩ {x | normal s ⬝ᵥ x ≤ 3}

/-- Each octant is a finite intersection of measurable coordinate slabs. -/
private theorem octant_meas (s : Signs) : MeasurableSet (octant s) := by
  unfold octant
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro i
  rw [setOf_and]
  exact (isClosed_le continuous_const (continuous_const.mul (continuous_apply i))).measurableSet.inter
    (isClosed_le (continuous_const.mul (continuous_apply i)) continuous_const).measurableSet

/-- The diagonal inequality cuts out a measurable subset of the octant. -/
private theorem cut_meas (s : Signs) : MeasurableSet (cut s) := by
  have hc : Continuous (fun x : Point => normal s ⬝ᵥ x) := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  exact (octant_meas s).inter (isClosed_le hc continuous_const).measurableSet

/-- In the selected octant every signed coordinate equals its absolute value. -/
private theorem octant_iff (x : Point) (s : Signs) :
    x ∈ octant s ↔ x ∈ cube ∧ ∀ i, normal s i * x i = |x i| := by
  constructor
  · intro h
    have hl (i : Fin 3) : normal s i * x i = |x i| := by
      have he := (h i).1
      cases e : s i <;> simp only [normal,e,Bool.false_eq_true,if_false,if_true,one_mul,neg_mul] at he ⊢
      · exact (abs_of_nonpos (by linarith)).symm
      · exact (abs_of_nonneg he).symm
    have hb (i : Fin 3) : |x i| ≤ 2 := (hl i) ▸ (h i).2
    exact ⟨⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩, hl⟩
  · rintro ⟨h,he⟩ i
    rw [he i]
    exact ⟨abs_nonneg _, abs_le.mpr ⟨h.1 i,h.2 i⟩⟩

/-- Every point of the cube belongs to at least one of the eight closed octants. -/
private theorem cover : (⋃ s, octant s) = cube := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨s,h⟩
    exact ((octant_iff x s).mp h).1
  · intro h
    let s : Signs := fun i => decide (0 ≤ x i)
    refine ⟨s, (octant_iff x s).mpr ⟨h, fun i => ?_⟩⟩
    simp only [normal,s,decide_eq_true_eq]
    split
    · rw [one_mul, abs_of_nonneg (by assumption)]
    · rw [neg_mul, one_mul, abs_of_nonpos (by linarith)]

/-- In each octant the single diagonal cut imposes the bound on total absolute coordinate size. -/
private theorem cell_cover : (⋃ s, cut s) = unitCell := by
  ext x
  have eq {s : Signs} (h : x ∈ octant s) :
      normal s ⬝ᵥ x = |x 0| + |x 1| + |x 2| := by
    simp only [dotProduct, Fin.sum_univ_three, ((octant_iff x s).mp h).2]
  rw [mem_iUnion]
  constructor
  · rintro ⟨s,h,he⟩
    have hc := ((octant_iff x s).mp h).1
    exact ⟨fun i => by rw [mul_one]; exact abs_le.mpr ⟨hc.1 i,hc.2 i⟩,
      by rw [mul_one, ← eq h]; exact he⟩
  · rintro ⟨h,he⟩
    simp only [mul_one] at h he
    have hc : x ∈ cube := ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
    rw [← cover, mem_iUnion] at hc
    obtain ⟨s,hs⟩ := hc
    exact ⟨s,hs, show normal s ⬝ᵥ x ≤ 3 by rw [eq hs]; exact he⟩

/-- A linear functional nonzero at a given point has a null kernel. -/
private theorem ker_null (f : Point →ₗ[ℝ] ℝ) (p : Point) (hp : f p ≠ 0) :
    volume {x : Point | f x = 0} = 0 := by
  apply Measure.addHaar_submodule volume (LinearMap.ker f)
  intro h
  apply hp
  rw [LinearMap.ker_eq_top.mp h, LinearMap.zero_apply]

/-- Distinct octants can meet only where a coordinate vanishes. -/
private theorem octant_disjoint : Pairwise (Function.onFun (AEDisjoint volume) octant) := by
  intro s t h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let f : Point →ₗ[ℝ] ℝ := LinearMap.proj i
  apply measure_mono_null _ (ker_null f (fun _ => 1) (by exact one_ne_zero))
  rintro x ⟨hs,ht⟩
  change x i = 0
  have a := (hs i).1
  have b := (ht i).1
  cases e : s i <;> cases d : t i <;> simp [normal,e,d] at a b hi <;> linarith

/-- The cutting plane is a translate of a proper kernel, so its volume is zero. -/
private theorem diagonal_null (s : Signs) :
    volume {x : Point | normal s ⬝ᵥ x = 3} = 0 := by
  let f : Point →ₗ[ℝ] ℝ := {
    toFun := fun x => normal s ⬝ᵥ x
    map_add' := dotProduct_add (normal s)
    map_smul' := fun a x => dotProduct_smul _ _ _ }
  have hp : f (normal s) = 3 := by
    have he (i : Fin 3) : normal s i * normal s i = 1 := by
      unfold normal
      split <;> norm_num
    change normal s ⬝ᵥ normal s = 3
    simp only [dotProduct, Fin.sum_univ_three,he]
    norm_num
  -- Translate by the negative normal, whose pairing with the normal is minus three.
  have hz := ker_null f (normal s) (by rw [hp]; norm_num)
  rw [← measure_preimage_add volume (-normal s)] at hz
  apply measure_mono_null _ hz
  intro x hx
  change f (-normal s + x) = 0
  rw [map_add, map_neg, hp, show f x = 3 from hx]
  norm_num


/-- Reflection in an arbitrary point preserves Cartesian Lebesgue measure. -/
theorem reflection_preserves {n : ℕ} (p : Fin n → ℝ) :
    MeasurePreserving (fun x => p - x) volume volume := by
  letI : (volume : Measure (Fin n → ℝ)).IsNegInvariant := by
    constructor
    apply Measure.ext
    intro u hu
    change (Measure.map Neg.neg volume) u = volume u
    rw [Measure.map_apply (by fun_prop) hu]
    have e : Neg.neg ⁻¹' u = (fun x => (-1:ℝ) • x) '' u := by
      ext x
      simp
    rw [e, image_smul, Measure.addHaar_smul, abs_pow]
    simp
  exact Measure.measurePreserving_sub_left volume p

/-- Central reflection in the octant center exchanges the halves up to their common null face. -/
private theorem reflection_cut (s : Signs) :
    volume (octant s) = volume (cut s) + volume (cut s) := by
  let r := fun x : Point => (2 : ℝ) • normal s - x
  have hr : MeasurePreserving r volume volume :=
    reflection_preserves _
  have a (x : Point) (i : Fin 3) : normal s i * r x i = 2 - normal s i * x i := by
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    unfold normal
    split <;> ring
  -- The signed coordinate sum changes from its original value to six minus that value.
  have b (x : Point) : normal s ⬝ᵥ r x = 6 - normal s ⬝ᵥ x := by
    simp only [dotProduct, Fin.sum_univ_three, a]
    ring
  have c (x : Point) : r x ∈ octant s ↔ x ∈ octant s := by
    constructor <;> intro h i <;> specialize h i <;> rw [a] at * <;> constructor <;> linarith
  have e : octant s = cut s ∪ r ⁻¹' cut s := by
    ext x
    change x ∈ octant s ↔ (x ∈ octant s ∧ normal s ⬝ᵥ x ≤ 3) ∨
      (r x ∈ octant s ∧ normal s ⬝ᵥ r x ≤ 3)
    rw [c,b]
    constructor
    · intro hx
      rcases le_total (normal s ⬝ᵥ x) 3 with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,by linarith⟩
    · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
  -- A point in both halves has signed sum exactly three. Discard this overlap only after showing it is
  -- null.
  have hd : AEDisjoint volume (cut s) (r ⁻¹' cut s) := by
    apply measure_mono_null _ (diagonal_null s)
    rintro x ⟨⟨_,h⟩,_,h'⟩
    change normal s ⬝ᵥ x ≤ 3 at h
    change normal s ⬝ᵥ r x ≤ 3 at h'
    change normal s ⬝ᵥ x = 3
    linarith [b x]
  rw [e, measure_union₀ ((cut_meas s).preimage hr.measurable).nullMeasurableSet hd,
    hr.measure_preimage (cut_meas s).nullMeasurableSet]

/-- The eight half octants have total volume 32. -/
theorem unitCell_measure : volume.real unitCell = 32 := by
  have hc : Pairwise (Function.onFun (AEDisjoint volume) cut) :=
    fun i j hij => (octant_disjoint hij).mono inter_subset_left inter_subset_left
  -- Sum the halving identities and use null overlaps for both unions.
  have eq : volume cube = 2 * volume unitCell := by
    rw [← cover, ← cell_cover, measure_iUnion₀ octant_disjoint
      (fun s => (octant_meas s).nullMeasurableSet),
      measure_iUnion₀ hc (fun s => (cut_meas s).nullMeasurableSet)]
    simp_rw [reflection_cut]
    rw [ENNReal.tsum_add, two_mul]
  have hv : (volume cube).toReal = 64 := by
    rw [cube, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
    norm_num
  rw [eq, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hv
  rw [measureReal_def]
  linarith

/-- The three columns of an arbitrary deformation in the original coordinates. -/
def deform (x y z : Point) := (edgeMatrix 0 x y z).toLin'

/-- Express the linear image of an input as a combination of the three columns. -/
theorem deform_apply (x y z a : Point) :
    deform x y z a = a 0 • x + a 1 • y + a 2 • z := by
  funext i
  simp [deform,edgeMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

/-- The oriented volume factor is the scalar triple product of the columns. -/
theorem deform_det (x y z : Point) :
    LinearMap.det (deform x y z) = triple x y z := by
  rw [deform, LinearMap.det_toLin', edgeMatrix_det, orient, sub_zero, sub_zero, sub_zero]

/-- Lebesgue volume of a translated and linearly deformed Kelvin cell. -/
theorem deformed_measure (p x y z : Point) :
    volume.real ((fun a => p + deform x y z a) '' unitCell) = |triple x y z| * 32 := by
  have e : (fun a => p + deform x y z a) '' unitCell =
      (fun b => p + b) '' (deform x y z '' unitCell) := (image_image _ _ _).symm
  -- Remove the translation before applying the linear image formula.
  rw [measureReal_def, e, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    deform_det, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ← measureReal_def, unitCell_measure]

/-- A translated linear image preserves the cell volume exactly when its absolute determinant is one. -/
theorem equal_volume (p x y z : Point) :
    volume.real ((fun a => p + deform x y z a) '' unitCell) = volume.real unitCell ↔
    |triple x y z| = 1 := by
  rw [deformed_measure,unitCell_measure]
  constructor <;> intro h <;> linarith

end
end Synergetics.Kelvin.Area

