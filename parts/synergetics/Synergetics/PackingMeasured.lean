import Synergetics.PackingDensity
import Synergetics.PackingLimitExamples

/-!
# The two exhibited packings as candidates for the unrestricted optimum
We use the upper density as a limsup of ratios of Lebesgue measures.
The proof passes through an actual limit for both of our examples.

A positive separation s lets us replace an indexed family of centers
by its range and use balls of radius s/2. If the real occupied
fraction about zero converges, `density_of_limit` identifies the
extended nonnegative density with its limit. Compare the definitions
in [HariharanMa2026], lines 100-107 and 247-250.

The two examples give lower bounds on the unrestricted supremum.
For their values see [Hales2005], Theorem 1.1 and the next sentence,
and [Viazovska2017], p. 992, before Theorem 1. Those papers also
prove optimality. For a Lean counterpart to `e8_value` see
[MehtaMa2026], E8Packing_density at line 673, which uses a periodic
density formula.

References
[HariharanMa2026] Sidharth Hariharan and Gareth Ma.
SpherePacking.lean.
Sphere-Packing-Lean, Basic, revision a7edea16ba53, 2026.

[Hales2005] Thomas C. Hales.
A proof of the Kepler conjecture.
Annals of Mathematics 162, 1065-1185, 2005. doi:10.4007/annals.2005.162.1065

[MehtaMa2026] Bhavik Mehta and Gareth Ma.
E8.lean.
Sphere-Packing-Lean, Basic, revision a7edea16ba53, 2026.

[Viazovska2017] Maryna S. Viazovska.
The sphere packing problem in dimension 8.
Annals of Mathematics 185, 991-1015, 2017. doi:10.4007/annals.2017.185.3.7
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing.Global
open MeasureTheory Set Filter Topology
variable {n : ℕ} {ι : Type*} {x : ι → Space n} {s : ℝ}

/-- Form an arrangement from the range of a separated family. -/
def unlabel (x : ι → Space n) (hs : 0 < s)
    (h : ∀ i j, i ≠ j → s ≤ dist (x i) (x j)) : Arrangement n where
  centers := Set.range x
  separation := s
  positive := hs
  separated := by
    rintro ⟨_,⟨i,rfl⟩⟩ ⟨_,⟨j,rfl⟩⟩ ne
    exact h i j (fun e => ne (Subtype.ext (congrArg x e)))

/-- Removing the indices preserves the union of open balls. -/
theorem unlabel_balls (hs : 0 < s) (h : ∀ i j, i ≠ j → s ≤ dist (x i) (x j)) :
    balls (unlabel x hs h) = ⋃ i, Metric.ball (x i) (s/2) := by
  ext z
  -- Match membership in a union over the range with an index witnessing it.
  simp only [balls,mem_iUnion]
  constructor
  · rintro ⟨⟨_,⟨i,rfl⟩⟩,a⟩
    exact ⟨i,a⟩
  · rintro ⟨i,a⟩
    exact ⟨⟨_,⟨i,rfl⟩⟩,a⟩

/-- A real limit of the fractions at the origin computes the density of the range. -/
theorem density_of_limit (hs : 0 < s) (h : ∀ i j, i ≠ j → s ≤ dist (x i) (x j))
    {d : ℝ} (conv : Tendsto (coveredFraction x (s/2) 0) atTop (𝓝 d)) :
    density (unlabel x hs h) = ENNReal.ofReal d := by
  unfold density
  -- Convert the real limit before taking the limsup.
  apply Tendsto.limsup_eq
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp conv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hp
  -- For positive R the observation volume is positive and finite.
  have hv : 0 < volume.real (Metric.ball (0 : Space n) R) := by
    apply ENNReal.toReal_pos _ measure_ball_lt_top.ne
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hp)).ne'
  have hf : volume (occupiedSet x (s/2) 0 R) ≠ ⊤ :=
    (measure_mono (inter_subset_left (t := ⋃ i, Metric.ball (x i) (s/2))
      (s := Metric.ball (0 : Space n) R))).trans_lt measure_ball_lt_top |>.ne
  rw [Function.comp_apply,coveredFraction,ENNReal.ofReal_div_of_pos hv,Measure.real,Measure.real,
    ENNReal.ofReal_toReal hf,ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    fraction,unlabel_balls,occupiedSet,inter_comm]

/-- The face-centered cubic sites with separation equal to the square root of two. -/
def fccArrangement : Arrangement 3 :=
  unlabel (fun p : FCCSite => center p.val) (show 0 < Real.sqrt 2 by positivity)
    (fun i j ne => fcc_minimum i.property j.property (fun e => ne (Subtype.ext e)))

/-- The eight-dimensional E8 sites with the same separation. -/
def e8Arrangement : Arrangement 8 :=
  unlabel (fun p : E8.E8Site => E8.location p.val) (show 0 < Real.sqrt 2 by positivity)
    (fun i j ne => E8.minimum i.property j.property (fun e => ne (Subtype.ext e)))

/-- The face-centered cubic arrangement has density pi divided by the square root of eighteen. -/
theorem fcc_value : density fccArrangement = ENNReal.ofReal (Real.pi / Real.sqrt 18) := by
  -- Put the real limit in the usual square-root normalization.
  rw [show Real.sqrt 18 = 3 * Real.sqrt 2 by
    rw [show (18 : ℝ) = 9 * 2 by norm_num,Real.sqrt_mul (by norm_num)]
    rw [show (9 : ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]]
  exact density_of_limit _ _ (fcc_density (fun _ => 0))

/-- The E8 arrangement has density pi to the fourth divided by 384. -/
theorem e8_value : density e8Arrangement = ENNReal.ofReal Real.pi ^ 4 / 384 := by
  have h : density e8Arrangement = ENNReal.ofReal (Real.pi^4 / 384) :=
    density_of_limit _ _ (E8.density (fun _ => 0))
  rw [h,ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_pow Real.pi_pos.le,
    ENNReal.ofReal_ofNat]

/-- The exhibited cubic arrangement gives a lower bound on the optimum in dimension three. -/
theorem fcc_lower : ENNReal.ofReal (Real.pi / Real.sqrt 18) ≤ optimum 3 :=
  fcc_value.symm.le.trans (le_optimum _)

/-- The exhibited E8 arrangement gives a lower bound on the optimum in dimension eight. -/
theorem e8_lower : ENNReal.ofReal Real.pi ^ 4 / 384 ≤ optimum 8 :=
  e8_value.symm.le.trans (le_optimum _)

end Synergetics.Packing.Global
end
