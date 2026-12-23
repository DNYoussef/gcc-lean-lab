import CrossMath.Units
import CrossMath.Icosa

/-!
# The equal-edge obstruction

The input here is the computed Lebesgue measure of a twelve-vertex convex hull.
Irrationality is a consequence of the square of the measured ratio.

# Why a common volume scale cannot clear both values

Use a regular tetrahedron and a regular icosahedron with the same edge length. The exact volume
ratio from the imported Icosa.relative_volume agrees with the formula on p. 3 of [Gray2007]. The
18.51 in [FullerEqual1997], Section 611.01, is an approximation. Squaring the exact value gives
one hundred plus 150 times the golden ratio. Its irrationality [DedeckerEtAl2020] forces the
original ratio to be irrational as well.

A common positive unit cancels from the ratio in `no_common_unit`. The same
arithmetic rules out writing the equal-edge icosahedron as the exact union of
finitely many compact convex parts with pairwise disjoint interiors if all the
relative volumes are rational. Boundaries may touch.

For `no_fcc_dissection` every tetrahedral piece must have all four vertices on the fixed
face-centered cubic lattice. The determinant rule in [BlancoSantos2018], p. 2, uses lattice
coordinates. Here the even coordinate sum condition makes the ordinary integer determinant even,
so halving its magnitude still gives an integer in the reference units. The obstruction leaves
other edge ratios and pieces of irrational volume open.

References
[Gray2007] R. W. Gray, Icosahedron, Encyclopedia Polyhedra, 2007.
[FullerEqual1997] R. Buckminster Fuller with E. J. Applewhite, Synergetics, Explorations in the
Geometry of Thinking, Estate electronic edition, 1997.
[DedeckerEtAl2020] A. Dedecker, A. Soloyev, J. Xu and K. Szewczyk,
Mathlib.NumberTheory.Real.GoldenRatio, Mathlib, file copyright year, 2020.
[BlancoSantos2018] M. Blanco and F. Santos, Non-spanning lattice 3-polytopes, Preprint version
3, 2018, arXiv:1711.07603.
-/
noncomputable section
namespace CrossMath.Obstruction
open Synergetics MeasureTheory Real

/-- Express the square of the measured ratio as an affine function of the golden ratio. -/
theorem square_identity :
    relativeVolume Icosa.solid ^ 2 = 100 + 150 * goldenRatio := by
  rw [Icosa.relative_volume, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), goldenRatio]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- A rational value would give a rational expression for the golden ratio. -/
theorem ratio_irrational : Irrational (relativeVolume Icosa.solid) := by
  rintro ⟨q, hq⟩
  apply gold_irrational.ne_rat ((q^2 - 100)/150)
  push_cast
  rw [hq, square_identity]
  ring

/-- Any common unit assigns an irrational number to at least one of the two solids. -/
theorem no_common_unit (u : ℝ) (hu : 0 < u) :
    Irrational (Units.units u hu (volume.real (hull v w z apex))) ∨
    Irrational (Units.units u hu (volume.real Icosa.solid)) := by
  by_contra! h
  obtain ⟨p, hp'⟩ := not_not.mp h.1
  obtain ⟨q, hq'⟩ := not_not.mp h.2
  -- Take the quotient of the two purported rational readings in the same unit.
  apply ratio_irrational.ne_rat (q/p)
  rw [Rat.cast_div, hp', hq', Units.ratio_fixed]
  rfl

/-- Every such finite compact convex dissection must contain a piece with irrational volume
relative to the reference tetrahedron. -/
theorem no_rational_dissection {ι : Type*} [Fintype ι] {f : ι → Set Point}
    (D : Dissection Icosa.solid f) (hc : ∀ i, IsCompact (f i)) (hv : ∀ i, Convex ℝ (f i))
    (q : ι → ℚ) :
    ¬ ∀ i, relativeVolume (f i) = (q i : ℝ) := by
  intro h
  apply ratio_irrational.ne_rat (∑ i, q i)
  -- The dissection identity adds the rational readings even when boundaries meet.
  rw [dissection_sum D hc hv, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => h i

/-- Even the *number* of 1/24 chambers cannot work, before placement is considered. -/
theorem no_flag_count (n : ℕ) (σ : Flags.Order4) :
    (n:ℝ) * relativeVolume (Flags.part reference σ) ≠ relativeVolume Icosa.solid := by
  rw [Flags.unit_part]
  have h := ratio_irrational.ne_rat (n*(1/24))
  push_cast at h
  exact h.symm

/-- No finite family of tetrahedra with all vertices on the specified face-centered cubic
lattice dissects this solid. -/
theorem no_fcc_dissection {ι : Type*} [Fintype ι]
    (a b c d : ι → Synergetics.Lattice.Site)
    (h : ∀ i, Synergetics.Lattice.fcc (a i) ∧ Synergetics.Lattice.fcc (b i) ∧
      Synergetics.Lattice.fcc (c i) ∧ Synergetics.Lattice.fcc (d i)) :
    ¬ Dissection Icosa.solid (fun i =>
      hull (Synergetics.Lattice.embed (a i)) (Synergetics.Lattice.embed (b i))
        (Synergetics.Lattice.embed (c i)) (Synergetics.Lattice.embed (d i))) := by
  intro D
  -- The lattice volume theorem already accounts for every tetrahedron and the union.
  obtain ⟨n,hn⟩ := Synergetics.Lattice.region_whole a b c d h D
  exact ratio_irrational.ne_nat n hn

end CrossMath.Obstruction
