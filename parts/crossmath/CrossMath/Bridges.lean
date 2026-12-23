import CrossMath.Solids
import CrossMath.Obstruction
import CrossMath.Frequency
import CrossMath.Algebra

/-!
# Measurement, dilation and algebra in a single coordinate convention

The area norm uses the face bivector. For volume we first dilate the actual
set in the vector space, then take its Haar measure. Positivity of the real
volume excludes both null sets and infinite measure.

# A cubic law for the volume of a dilated set

Dilate a set in three dimensions by a nonnegative scale. By the Haar measure identity
in [VanDoornGouezel2021] its relative volume scales by the cube of that factor.
Rescaling the reference edge from the square root of two to two explains the
conversion in `S3_measured`. Compare [FullerUnits1997], Sections 982.45-46 and 982.54.

For positive relative volume, `volume_hasD` says that the slope in logarithmic coordinates is
three. The bigeometric derivative encodes this as the exponential of three [Grossman1983], pp.
23 and 25-26, and [KaymakYalcin2023], equation (20). For the icosahedron the irrational constant
from the formula on p. 3 of [Gray2007] affects the intercept only.

Two algebraic calculations check the units. A bivector represents a parallelogram
[Hestenes2003], Figure 2, with twice the area of the triangle. Section 3.3 and Appendix A of
[Lundholm2015] give the volume from the blade magnitude even when the points are dependent. The
grade-three evaluation here uses an alternating form [Wieser2022] calibrated by the reference
tetrahedron. In `blade_volume` the absolute value removes orientation. For comparison,
[Wang2026] relates volume to measure for an affinely independent simplex in a separate Mathlib
revision.

References
[VanDoornGouezel2021] F. van Doorn and S. Gouezel, MeasureTheory.Measure.Lebesgue.EqHaar,
Mathlib, file copyright year, 2021.
[FullerUnits1997] R. Buckminster Fuller with E. J. Applewhite, Synergetics, Explorations in the
Geometry of Thinking, Estate electronic edition, 1997.
[Grossman1983] M. Grossman, Bigeometric Calculus: A System with a Scale-Free Derivative,
Archimedes Foundation, 1983, isbn:0977117030.
[KaymakYalcin2023] S. Kaymak and N. Yalcin, On Bigeometric Laplace Integral Transform, Journal
of the Institute of Science and Technology 13(3), 2023, doi:10.21597/jist.1283580.
[Gray2007] R. W. Gray, Icosahedron, Encyclopedia Polyhedra, 2007.
[Hestenes2003] D. Hestenes, Oersted Medal Lecture 2002: Reforming the mathematical language of
physics, American Journal of Physics 71, 2003, doi:10.1119/1.1522700.
[Wieser2022] E. Wieser, ExteriorAlgebra.OfAlternating, Mathlib, file copyright year, 2022.
[Wang2026] W. Wang, Mathlib.Geometry.Euclidean.Volume.MeasureSimplex, Mathlib, comparison
revision, 2026.
[Lundholm2015] D. Lundholm, Geometric extensions of many-particle Hardy inequalities, Journal of
Physics A 48, 175203, 2015, doi:10.1088/1751-8113/48/17/175203.
-/
noncomputable section
namespace CrossMath.Bridges
open scoped Pointwise
open Synergetics MeasureTheory GK

/-- A nonnegative dilation acts on relative volume by its cube, including at scale zero. -/
theorem relative_scale {r : ℝ} (hr : 0 ≤ r) (K : Set Point) :
    relativeVolume (r • K) = r^3 * relativeVolume K := by
  have h : Module.finrank ℝ Point = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
  simp only [relativeVolume, measureReal_def]
  -- Apply Haar scaling to the numerator. The reference tetrahedron in the denominator stays
  -- fixed.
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

/-- Measure the dilated set as a positive function of positive scale. -/
def volumeLaw (K : Set Point) (hK : 0 < relativeVolume K) (x : Pos) : Pos :=
  ⟨relativeVolume (x.val • K), by
    rw [relative_scale x.property.le]
    exact mul_pos (pow_pos x.property _) hK⟩

/-- The bigeometric derivative is constant and decodes to the dimension three. -/
theorem volume_hasD (K : Set Point) (hK : 0 < relativeVolume K) :
    ∀ x, HasD geometric geometric (volumeLaw K hK) (geometric 3) x := by
  -- A positive multiplier and the cubic scaling law suffice for the derivative test.
  apply (Frequency.elasticity_iff_power _ _).mpr
  refine ⟨_, hK, fun x => ?_⟩
  simp only [volumeLaw]
  rw [relative_scale x.property.le, mul_comm]
  exact congrArg (fun t => relativeVolume K * t)
    (by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast x.val 3).symm)

/-- The measured icosahedron has positive volume in reference units. -/
theorem icosa_pos : 0 < relativeVolume Icosa.solid := by
  rw [Icosa.relative_volume]
  positivity

/-- Irrational size and integral scaling exponent co-exist. -/
theorem icosa_law :
    Irrational (relativeVolume Icosa.solid) ∧
      ∀ x, HasD geometric geometric (volumeLaw Icosa.solid icosa_pos) (geometric 3) x :=
  ⟨Obstruction.ratio_irrational, volume_hasD _ icosa_pos⟩

/-- In the normalized metric the bivector square is minus four times the squared triangle area
times the fourth power of the scale. -/
theorem bivector_area (a b c : Point) (r : ℝ) :
    Geometric.blade Geometric.metric (1/2) (r • b - r • a) (r • c - r • a) ^ 2 =
      algebraMap ℝ _ (-4 * r^4 * Frequency.area a b c ^ 2) := by
  rw [Geometric.triangle_blade_square]
  apply congrArg (algebraMap ℝ _)
  -- The parallelogram has twice the triangle area. Squaring its area also squares the
  -- quadratic dilation factor.
  change -4 * Frequency.area (r • a) (r • b) (r • c) ^ 2 = _
  rw [Frequency.scale_area]
  ring

/-- The absolute calibrated blade of the scaled edges equals the relative volume of the scaled
hull. -/
theorem blade_volume (a b c d : Point) (x : Pos) :
    |Grassmann.signedTV (Grassmann.edgeBlade (x.val • a) (x.val • b) (x.val • c) (x.val • d))| =
      relativeVolume (x.val • hull a b c d) := by
  rw [Grassmann.edgeBlade_tv, scale_tv, abs_of_pos x.property,
    relative_scale x.property.le, hull_relative]

end CrossMath.Bridges
