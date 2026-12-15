import CrossMath.Units
import CrossMath.Icosa

/-!
# The equal-edge obstruction

The input here is the computed Lebesgue measure of a twelve-vertex convex hull.
Irrationality is a consequence of the square of the measured ratio.
-/
noncomputable section
namespace CrossMath.Obstruction
open Synergetics MeasureTheory Real

theorem square_identity :
    relativeVolume Icosa.solid ^ 2 = 100 + 150 * goldenRatio := by
  rw [Icosa.relative_volume, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), goldenRatio]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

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
  apply ratio_irrational.ne_rat (q/p)
  rw [Rat.cast_div, hp', hq', Units.ratio_fixed]
  rfl

theorem no_rational_dissection {ι : Type*} [Fintype ι] {f : ι → Set Point}
    (D : Dissection Icosa.solid f) (hc : ∀ i, IsCompact (f i)) (hv : ∀ i, Convex ℝ (f i))
    (q : ι → ℚ) :
    ¬ ∀ i, relativeVolume (f i) = (q i : ℝ) := by
  intro h
  apply ratio_irrational.ne_rat (∑ i, q i)
  rw [dissection_sum D hc hv, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => h i

/-- Even the *number* of 1/24 chambers cannot work, before placement is considered. -/
theorem no_flag_count (n : ℕ) (σ : Flags.Order4) :
    (n:ℝ) * relativeVolume (Flags.part reference σ) ≠ relativeVolume Icosa.solid := by
  rw [Flags.unit_part]
  have h := ratio_irrational.ne_rat (n*(1/24))
  push_cast at h
  exact h.symm

theorem no_fcc_dissection {ι : Type*} [Fintype ι]
    (a b c d : ι → Synergetics.Lattice.Site)
    (h : ∀ i, Synergetics.Lattice.fcc (a i) ∧ Synergetics.Lattice.fcc (b i) ∧
      Synergetics.Lattice.fcc (c i) ∧ Synergetics.Lattice.fcc (d i)) :
    ¬ Dissection Icosa.solid (fun i =>
      hull (Synergetics.Lattice.embed (a i)) (Synergetics.Lattice.embed (b i))
        (Synergetics.Lattice.embed (c i)) (Synergetics.Lattice.embed (d i))) := by
  intro D
  obtain ⟨n,hn⟩ := Synergetics.Lattice.region_whole a b c d h D
  exact ratio_irrational.ne_nat n hn

end CrossMath.Obstruction
