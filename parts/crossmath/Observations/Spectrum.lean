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

A velocity is allowed when it preserves all 24 unbraced bars to first order.
Equip that space and the six brace readings with Euclidean pairings. The
map B sends each allowed velocity to its readings. Compare
[PellegrinoCalladine1986, (6)-(7)] for ordinary elongation rates and
[Schulze2009, Theorem 3.2] for symmetry types of bar strains.

The witness in `eigen` is the lift divided by its positive denominator.
The first pairing identity identifies the witness as the adjoint of B
applied to the pattern [DupuisMacbeth2021, LinearMap.adjoint_inner_left].
Applying B to this witness gives `gain` times the pattern. Thus each
gain is an eigenvalue of B B* on the output space. In [Axler2023, 7.65]
take the operator to be the adjoint of B and square its singular values.
For example, substitute x = 1 in `num` and `den` in Directions. The ratios
are 128/8 once, 16/1 twice and 384/24 three times. Each gain is sixteen,
corresponding to a singular value of four.

The six patterns are orthogonal. Their squared norms range from two to
twelve. Dividing the pairings by these norms squared gives `reconstruct`.
Compare the normalized expansion in [MyersEtAl2020, OrthonormalBasis.sum_repr'].
This accounts for every output vector even at coincident or zero gains.
The result concerns the restricted map only.

References
[PellegrinoCalladine1986] S. Pellegrino and C. R. Calladine, Matrix Analysis of Statically and
Kinematically Indeterminate Frameworks, Int. J. Solids Structures 22, 1986,
doi:10.1016/0020-7683(86)90014-4.
[Schulze2009] B. Schulze, Block-diagonalized rigidity matrices of symmetric frameworks and
applications, preprint v1, 2009, arXiv:0906.3377v1.
[DupuisMacbeth2021] F. Dupuis and H. Macbeth, Mathlib.Analysis.InnerProductSpace.Adjoint, Lean
Mathlib, file copyright, 2021.
[Axler2023] S. Axler, Linear Algebra Done Right, preliminary fourth edition, Chapter 7,
September 7, 2023.
[MyersEtAl2020] J. Myers, S. Gouezel and H. Macbeth, Mathlib.Analysis.InnerProductSpace.PiL2,
Lean Mathlib, file copyright, 2020.
-/
noncomputable section
namespace Observations.Spectrum
open CrossMath CrossMath.Rigidity CrossMath.Struts

/-- Response numerator divided by its positive scale factor. -/
def gain (x : ℝ) (j : Fin 6) : ℝ := num x j / den x j

/-- Assemble the base flex, scaled adjoint identity and output equation for each of the six
labels. -/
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

/-- Exhibit a flex representing the pattern under the adjoint pairing
and verify its six brace readings. -/
theorem eigen (x : ℝ) (j : Fin 6) :
    ∃ v ∈ LinearMap.ker (rigidity (frame x) unbraced),
      (∀ u ∈ LinearMap.ker (rigidity (frame x) unbraced),
         pairing v u = ∑ i, pattern j i * strain x u i) ∧
      (∀ i, strain x v i = gain x j * pattern j i) := by
  obtain ⟨hb,ha,he⟩ := certificate x j
  -- Rescale the lift inside the kernel. This step divides only by a positive denominator.
  refine ⟨(den x j)⁻¹ • liftMode x j, Submodule.smul_mem _ _ hb, ?_, ?_⟩
  · intro u hu
    have e (c : ℝ) (v : Sites 12 3) : pairing (c • v) u = c * pairing v u := by
      simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rw [e,ha u hu,inv_mul_cancel_left₀ (den_pos x j).ne']
  · intro i
    -- Linearity of the strain map transports the same rescaling to the output.
    have e (c : ℝ) (v : Sites 12 3) : strain x (c • v) i = c * strain x v i := by
      simp only [strain,map_smul,Pi.smul_apply,smul_eq_mul]
    rw [e,he i,gain]
    ring

set_option maxHeartbeats 2500000 in
/-- The pattern Gram matrix is diagonal with entries 6, 4, 12, 2, 2 and 2. -/
theorem orthogonal (i j : Fin 6) :
    ∑ r, pattern i r * pattern j r =
      if i = j then (![6,4,12,2,2,2] : Fin 6 → ℝ) i else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, pattern]

/- Dividing each pattern's measured coefficient by its squared norm
reconstructs an arbitrary six-vector exactly. -/
set_option maxHeartbeats 2500000 in
/-- Recover any six-vector coordinate by coordinate from its projections onto the patterns. -/
theorem reconstruct (y : Fin 6 → ℝ) (r : Fin 6) :
    ∑ j, ((∑ i, pattern j i * y i) / (![6,4,12,2,2,2] : Fin 6 → ℝ) j) *
      pattern j r = y r := by
  -- Six coordinate checks verify the expansion without introducing an abstract basis.
  fin_cases r <;> norm_num [Fin.sum_univ_succ, pattern] <;> ring_nf <;> rfl

end Observations.Spectrum
