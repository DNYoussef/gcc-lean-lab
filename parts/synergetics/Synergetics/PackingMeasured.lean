import Synergetics.PackingDensity
import Synergetics.PackingLimitExamples

/-!
# The two exhibited packings as candidates for the unrestricted optimum
We use the upper density as a limsup of ratios of Lebesgue measures.
The proof passes through an actual limit for both of our examples.
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing.Global
open MeasureTheory Set Filter Topology
variable {n : ℕ} {ι : Type*} {x : ι → Space n} {s : ℝ}

def unlabel (x : ι → Space n) (hs : 0 < s)
    (h : ∀ i j, i ≠ j → s ≤ dist (x i) (x j)) : Arrangement n where
  centers := Set.range x
  separation := s
  positive := hs
  separated := by
    rintro ⟨_,⟨i,rfl⟩⟩ ⟨_,⟨j,rfl⟩⟩ ne
    exact h i j (fun e => ne (Subtype.ext (congrArg x e)))

theorem unlabel_balls (hs : 0 < s) (h : ∀ i j, i ≠ j → s ≤ dist (x i) (x j)) :
    balls (unlabel x hs h) = ⋃ i, Metric.ball (x i) (s/2) := by
  ext z
  simp only [balls,mem_iUnion]
  constructor
  · rintro ⟨⟨_,⟨i,rfl⟩⟩,a⟩
    exact ⟨i,a⟩
  · rintro ⟨i,a⟩
    exact ⟨⟨_,⟨i,rfl⟩⟩,a⟩

theorem density_of_limit (hs : 0 < s) (h : ∀ i j, i ≠ j → s ≤ dist (x i) (x j))
    {d : ℝ} (conv : Tendsto (coveredFraction x (s/2) 0) atTop (𝓝 d)) :
    density (unlabel x hs h) = ENNReal.ofReal d := by
  unfold density
  apply Tendsto.limsup_eq
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp conv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hp
  have hv : 0 < volume.real (Metric.ball (0 : Space n) R) := by
    apply ENNReal.toReal_pos _ measure_ball_lt_top.ne
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hp)).ne'
  have hf : volume (occupiedSet x (s/2) 0 R) ≠ ⊤ :=
    (measure_mono (inter_subset_left (t := ⋃ i, Metric.ball (x i) (s/2))
      (s := Metric.ball (0 : Space n) R))).trans_lt measure_ball_lt_top |>.ne
  rw [Function.comp_apply,coveredFraction,ENNReal.ofReal_div_of_pos hv,Measure.real,Measure.real,
    ENNReal.ofReal_toReal hf,ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    fraction,unlabel_balls,occupiedSet,inter_comm]

def fccArrangement : Arrangement 3 :=
  unlabel (fun p : FCCSite => center p.val) (show 0 < Real.sqrt 2 by positivity)
    (fun i j ne => fcc_minimum i.property j.property (fun e => ne (Subtype.ext e)))

def e8Arrangement : Arrangement 8 :=
  unlabel (fun p : E8.E8Site => E8.location p.val) (show 0 < Real.sqrt 2 by positivity)
    (fun i j ne => E8.minimum i.property j.property (fun e => ne (Subtype.ext e)))

theorem fcc_value : density fccArrangement = ENNReal.ofReal (Real.pi / Real.sqrt 18) := by
  rw [show Real.sqrt 18 = 3 * Real.sqrt 2 by
    rw [show (18 : ℝ) = 9 * 2 by norm_num,Real.sqrt_mul (by norm_num)]
    rw [show (9 : ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]]
  exact density_of_limit _ _ (fcc_density (fun _ => 0))

theorem e8_value : density e8Arrangement = ENNReal.ofReal Real.pi ^ 4 / 384 := by
  have h : density e8Arrangement = ENNReal.ofReal (Real.pi^4 / 384) :=
    density_of_limit _ _ (E8.density (fun _ => 0))
  rw [h,ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_pow Real.pi_pos.le,
    ENNReal.ofReal_ofNat]

theorem fcc_lower : ENNReal.ofReal (Real.pi / Real.sqrt 18) ≤ optimum 3 :=
  fcc_value.symm.le.trans (le_optimum _)

theorem e8_lower : ENNReal.ofReal Real.pi ^ 4 / 384 ≤ optimum 8 :=
  e8_value.symm.le.trans (le_optimum _)

end Synergetics.Packing.Global
end
