import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A common unrestricted density statement

The objects here allow any set of centers and any positive separation.
There is no lattice, periodicity, measurability-of-centers, or covering hypothesis.
The interface lemma permits different records for the same packings.
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing.Global
open MeasureTheory Filter

structure Arrangement (n : ℕ) where
  centers : Set (EuclideanSpace ℝ (Fin n))
  separation : ℝ
  positive : 0 < separation
  separated : Pairwise (separation ≤ dist · · : centers → centers → Prop)

variable {n : ℕ}

def balls (P : Arrangement n) :=
  ⋃ c : P.centers, Metric.ball (c : EuclideanSpace ℝ (Fin n)) (P.separation/2)

def fraction (P : Arrangement n) (R : ℝ) : ENNReal :=
  volume (balls P ∩ Metric.ball 0 R) / volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)

def density (P : Arrangement n) : ENNReal := limsup (fraction P) atTop

def optimum (n : ℕ) : ENNReal := ⨆ P : Arrangement n, density P

theorem le_optimum (P : Arrangement n) : density P ≤ optimum n :=
  le_iSup (fun Q : Arrangement n => density Q) P

theorem transfer {α : Type} (forget : α → Arrangement n)
    (onto : Function.Surjective forget) (d : α → ENNReal)
    (agree : ∀ a, density (forget a) = d a) :
    optimum n = ⨆ a, d a := by
  apply le_antisymm
  · apply iSup_le
    intro P
    obtain ⟨a,rfl⟩ := onto P
    rw [agree]
    exact le_iSup d a
  · apply iSup_le
    intro a
    rw [← agree]
    exact le_optimum _

theorem optimum_iff (Q : Arrangement n) :
    optimum n = density Q ↔ ∀ P : Arrangement n, density P ≤ density Q := by
  constructor
  · intro h P
    exact (le_optimum P).trans h.le
  · intro h
    exact le_antisymm (iSup_le h) (le_optimum Q)

end Synergetics.Packing.Global
end
