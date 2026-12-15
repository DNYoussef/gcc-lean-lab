import CrossMath.Solids
import CrossMath.Obstruction
import CrossMath.Frequency
import CrossMath.Algebra

/-!
# Measurement, dilation and algebra in a single coordinate convention

The area norm uses the face bivector. For volume we first dilate the actual
set in the vector space, then take its Haar measure. Positivity of the real
volume excludes both null sets and infinite measure.
-/
noncomputable section
namespace CrossMath.Bridges
open scoped Pointwise
open Synergetics MeasureTheory GK

theorem relative_scale {r : ℝ} (hr : 0 ≤ r) (K : Set Point) :
    relativeVolume (r • K) = r^3 * relativeVolume K := by
  have h : Module.finrank ℝ Point = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
  simp only [relativeVolume, measureReal_def]
  rw [Measure.addHaar_smul_of_nonneg _ hr, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr 3)]
  ring

/-- Changing the reference edge from √2 to 2 multiplies each coordinate by √2. -/
theorem S3_measured (K : Set Point) :
    Units.S3 * volume.real ((Real.sqrt 2) • K) = relativeVolume K := by
  have h := relative_scale (Real.sqrt_nonneg 2) K
  rw [Solids.actual_conversion] at h
  apply mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0)
  rw [mul_left_comm, h, ← mul_assoc, Units.S3_conversion.2.1]

def volumeLaw (K : Set Point) (hK : 0 < relativeVolume K) (x : Pos) : Pos :=
  ⟨relativeVolume (x.val • K), by
    rw [relative_scale x.property.le]
    exact mul_pos (pow_pos x.property _) hK⟩

theorem volume_hasD (K : Set Point) (hK : 0 < relativeVolume K) :
    ∀ x, HasD geometric geometric (volumeLaw K hK) (geometric 3) x := by
  apply (Frequency.elasticity_iff_power _ _).mpr
  refine ⟨_, hK, fun x => ?_⟩
  simp only [volumeLaw]
  rw [relative_scale x.property.le, mul_comm]
  exact congrArg (fun t => relativeVolume K * t)
    (by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast x.val 3).symm)

theorem icosa_pos : 0 < relativeVolume Icosa.solid := by
  rw [Icosa.relative_volume]
  positivity

/-- Irrational size and integral scaling exponent co-exist. -/
theorem icosa_law :
    Irrational (relativeVolume Icosa.solid) ∧
      ∀ x, HasD geometric geometric (volumeLaw Icosa.solid icosa_pos) (geometric 3) x :=
  ⟨Obstruction.ratio_irrational, volume_hasD _ icosa_pos⟩

theorem bivector_area (a b c : Point) (r : ℝ) :
    Geometric.blade Geometric.metric (1/2) (r • b - r • a) (r • c - r • a) ^ 2 =
      algebraMap ℝ _ (-4 * r^4 * Frequency.area a b c ^ 2) := by
  rw [Geometric.triangle_blade_square]
  apply congrArg (algebraMap ℝ _)
  change -4 * Frequency.area (r • a) (r • b) (r • c) ^ 2 = _
  rw [Frequency.scale_area]
  ring

theorem blade_volume (a b c d : Point) (x : Pos) :
    |Grassmann.signedTV (Grassmann.edgeBlade (x.val • a) (x.val • b) (x.val • c) (x.val • d))| =
      relativeVolume (x.val • hull a b c d) := by
  rw [Grassmann.edgeBlade_tv, scale_tv, abs_of_pos x.property,
    relative_scale x.property.le, hull_relative]

end CrossMath.Bridges
