import Observations.Certificate0
import Observations.Certificate1
import Observations.Certificate2
import Observations.Certificate3
import Observations.Certificate4
import Observations.Certificate5

/-!
# Matrix-free certificate for the complete restricted brace spectrum

For the flex space U of the 24 bars and the map B : U → ℝ⁶ of brace
rates, the vectors below are witnesses for B* applied to each pattern.
The two equations express the adjoint and eigenvector requirements.
-/
noncomputable section
namespace Observations.Spectrum
open CrossMath CrossMath.Rigidity CrossMath.Struts

def gain (x : ℝ) (j : Fin 6) : ℝ := num x j / den x j

theorem certificate (x : ℝ) (j : Fin 6) :
    liftMode x j ∈ LinearMap.ker (rigidity (frame x) unbraced) ∧
    (∀ u ∈ LinearMap.ker (rigidity (frame x) unbraced),
      pairing (liftMode x j) u = den x j * ∑ i, pattern j i * strain x u i) ∧
    (∀ i, strain x (liftMode x j) i = num x j * pattern j i) := by
  fin_cases j
  · exact ⟨base0 x, adjoint0 x, effect0 x⟩
  · exact ⟨base1 x, adjoint1 x, effect1 x⟩
  · exact ⟨base2 x, adjoint2 x, effect2 x⟩
  · exact ⟨base3 x, adjoint3 x, effect3 x⟩
  · exact ⟨base4 x, adjoint4 x, effect4 x⟩
  · exact ⟨base5 x, adjoint5 x, effect5 x⟩

theorem eigen (x : ℝ) (j : Fin 6) :
    ∃ v ∈ LinearMap.ker (rigidity (frame x) unbraced),
      (∀ u ∈ LinearMap.ker (rigidity (frame x) unbraced),
         pairing v u = ∑ i, pattern j i * strain x u i) ∧
      (∀ i, strain x v i = gain x j * pattern j i) := by
  obtain ⟨hb,ha,he⟩ := certificate x j
  refine ⟨(den x j)⁻¹ • liftMode x j, Submodule.smul_mem _ _ hb, ?_, ?_⟩
  · intro u hu
    have e (c : ℝ) (v : Sites 12 3) : pairing (c • v) u = c * pairing v u := by
      simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rw [e,ha u hu,inv_mul_cancel_left₀ (den_pos x j).ne']
  · intro i
    have e (c : ℝ) (v : Sites 12 3) : strain x (c • v) i = c * strain x v i := by
      simp only [strain,map_smul,Pi.smul_apply,smul_eq_mul]
    rw [e,he i,gain]
    ring

set_option maxHeartbeats 2500000 in
theorem orthogonal (i j : Fin 6) :
    ∑ r, pattern i r * pattern j r =
      if i = j then (![6,4,12,2,2,2] : Fin 6 → ℝ) i else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, pattern]

/- Dividing each pattern's measured coefficient by its squared norm
reconstructs an arbitrary six-vector exactly. -/
set_option maxHeartbeats 2500000 in
theorem reconstruct (y : Fin 6 → ℝ) (r : Fin 6) :
    ∑ j, ((∑ i, pattern j i * y i) / (![6,4,12,2,2,2] : Fin 6 → ℝ) j) *
      pattern j r = y r := by
  fin_cases r <;> norm_num [Fin.sum_univ_succ, pattern] <;> ring_nf <;> rfl

end Observations.Spectrum
