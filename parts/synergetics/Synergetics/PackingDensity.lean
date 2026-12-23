import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A common unrestricted density statement

The centers can form any set supplied with a positive lower bound on distances
between distinct centers.
There is no lattice, periodicity, measurability-of-centers, or covering hypothesis.
The interface lemma permits different records for the same packings.

The numerator counts covered volume inside the observation ball.
A packed ball crossing the observation boundary contributes only its
intersection. The window stays centered at zero. We take a limit
superior to allow the covered fraction to oscillate.

Compare [CohnZhao2013], section 1, p. 1, on upper density.
Pointwise agreement of densities bounds the representative supremum by the
arrangement supremum. In `transfer`, representing every arrangement as well
gives the other inequality. In `optimum_iff`
a proposed maximizer is already supplied. The lemma gives a way
to check it and makes no claim that a maximizer exists.

References
[CohnZhao2013] Henry Cohn and Yufei Zhao.
Sphere packing bounds via spherical codes.
Preprint, version 2, 2013. arxiv:1212.5966
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing.Global
open MeasureTheory Filter

/-- Choose centers and a positive minimum separation bound, valid for every pair of different centers.
-/
structure Arrangement (n : ℕ) where
  centers : Set (EuclideanSpace ℝ (Fin n))
  separation : ℝ
  positive : 0 < separation
  separated : Pairwise (separation ≤ dist · · : centers → centers → Prop)

variable {n : ℕ}

/-- Use open balls of half the separation, so centers at the minimum distance need no overlap allowance.
-/
def balls (P : Arrangement n) :=
  ⋃ c : P.centers, Metric.ball (c : EuclideanSpace ℝ (Fin n)) (P.separation/2)

/-- Divide the covered volume in the observation ball by its volume, in extended nonnegative reals. -/
def fraction (P : Arrangement n) (R : ℝ) : ENNReal :=
  volume (balls P ∩ Metric.ball 0 R) / volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)

/-- Take the upper limiting fraction as the observation radius tends to positive infinity. -/
def density (P : Arrangement n) : ENNReal := limsup (fraction P) atTop

/-- Take the least upper bound over all arrangements in this dimension. -/
def optimum (n : ℕ) : ENNReal := ⨆ P : Arrangement n, density P

/-- Each arrangement contributes one value to the supremum. -/
theorem le_optimum (P : Arrangement n) : density P ≤ optimum n :=
  le_iSup (fun Q : Arrangement n => density Q) P

/-- An alternative representation gives the same optimum if it covers every arrangement and preserves
density. -/
theorem transfer {α : Type} (forget : α → Arrangement n)
    (onto : Function.Surjective forget) (d : α → ENNReal)
    (agree : ∀ a, density (forget a) = d a) :
    optimum n = ⨆ a, d a := by
  apply le_antisymm
  -- For this direction every arrangement needs a representative. Its density is bounded by the other
  -- supremum.
  · apply iSup_le
    intro P
    obtain ⟨a,rfl⟩ := onto P
    rw [agree]
    exact le_iSup d a
  -- Each representative already maps to an arrangement, so the reverse inequality needs no
  -- surjectivity.
  · apply iSup_le
    intro a
    rw [← agree]
    exact le_optimum _

/-- A given arrangement attains the supremum exactly when its density bounds every competitor. -/
theorem optimum_iff (Q : Arrangement n) :
    optimum n = density Q ↔ ∀ P : Arrangement n, density P ≤ density Q := by
  constructor
  -- An attained supremum bounds all terms. Conversely an upper bound also bounds their supremum.
  · intro h P
    exact (le_optimum P).trans h.le
  · intro h
    exact le_antisymm (iSup_le h) (le_optimum Q)

end Synergetics.Packing.Global
end
