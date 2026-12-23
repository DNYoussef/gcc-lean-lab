import Observations.Weak

/-!
# Six directions for the brace response restricted to the unbraced flex space

The adjoint identity is quantified over all base flexes. All denominators
are cleared with positive factors. The coordinates and certificates were
found with symbolic linear algebra. This file gives the tables and proves
denominator positivity. The later certificates recheck the identities
by ring arithmetic on the actual bar data.

Separate six additional bar rates from the first 24 constraints. The readings
in `strain` are relative velocity dotted with the bar vector, so they are
half the derivatives of squared lengths. Pellegrino and Calladine
[PellegrinoCalladine1986, p. 414, (6)-(7)] use the transpose relation for
ordinary elongations. A change of length convention changes the scaling.

The six entries in each row of `pattern` come in three pairs. The first row
is constant. Two rows compare pair averages, and three take differences
within pairs. These are explicit unnormalized output coordinates. For the
general relation between symmetry and rigidity blocks see [Schulze2009,
Theorem 3.2]. No group decomposition is assumed here.

Each table row of `liftMode` supplies a candidate velocity. Pairing it with
any unbraced flex should give the corresponding weighted reading times the
denominator, a scaled adjoint identity as in LinearMap.adjoint_inner_left
[DupuisMacbeth2021]. The proof in this file is `den_pos` for all real x.
The six identities, their action under strain and completeness of the
patterns require the later certificates.

References
[PellegrinoCalladine1986] S. Pellegrino and C. R. Calladine, Matrix Analysis of Statically and
Kinematically Indeterminate Frameworks, Int. J. Solids Structures 22, 1986,
doi:10.1016/0020-7683(86)90014-4.
[Schulze2009] B. Schulze, Block-diagonalized rigidity matrices of symmetric frameworks and
applications, preprint v1, 2009, arXiv:0906.3377v1.
[DupuisMacbeth2021] F. Dupuis and H. Macbeth, Mathlib.Analysis.InnerProductSpace.Adjoint, Lean
Mathlib, file copyright, 2021.
-/
noncomputable section
namespace Observations.Spectrum
open CrossMath CrossMath.Rigidity CrossMath.Struts

/-- Sum corresponding products over the 36 real velocity coordinates. -/
def pairing (u v : Sites 12 3) : ℝ := ∑ i, ∑ j, u i j * v i j

/-- Read the six additional bar rates in their original order. -/
def strain (x : ℝ) (u : Sites 12 3) (j : Fin 6) : ℝ :=
  rigidity (frame x) bars u (Fin.natAdd 24 j)

/-- Six patterns on the three brace pairs, organized by common value, pair contrasts and
differences. -/
def pattern : Fin 6 → Fin 6 → ℝ :=
  ![![1, 1, 1, 1, 1, 1],
    ![1, 1, -1, -1, 0, 0],
    ![1, 1, 1, 1, -2, -2],
    ![1, -1, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 1, -1]]

/-- Positive multipliers for clearing the denominators in the six proposed adjoint identities. -/
def den (x : ℝ) : Fin 6 → ℝ :=
  ![5*x^2 - 6*x + 9, 1, 1, 5*x^2 + 2*x + 17, 5*x^2 + 2*x + 17, 5*x^2 + 2*x + 17]

/-- Numerators for the response along each pattern, with repeated values within each group. -/
def num (x : ℝ) : Fin 6 → ℝ :=
  ![128*x^2, 16, 16, 96*(x + 1)^2, 96*(x + 1)^2, 96*(x + 1)^2]

/-- Every denominator is positive on the full real line, even where a numerator is zero. -/
theorem den_pos (x : ℝ) (j : Fin 6) : 0 < den x j := by
  fin_cases j
  -- Five times the first denominator is the square of five x minus three, plus 36.
  · change (0:ℝ) < 5*x^2 - 6*x + 9
    nlinarith [sq_nonneg (5*x-3), sq_nonneg (5*x+1), sq_nonneg x]
  · change (0:ℝ) < 1
    norm_num
  · change (0:ℝ) < 1
    norm_num
  -- Five times each of the final three denominators is the square of five x plus one, plus 84.
  · change (0:ℝ) < 5*x^2 + 2*x + 17
    nlinarith [sq_nonneg (5*x-3), sq_nonneg (5*x+1), sq_nonneg x]
  · change (0:ℝ) < 5*x^2 + 2*x + 17
    nlinarith [sq_nonneg (5*x-3), sq_nonneg (5*x+1), sq_nonneg x]
  · change (0:ℝ) < 5*x^2 + 2*x + 17
    nlinarith [sq_nonneg (5*x-3), sq_nonneg (5*x+1), sq_nonneg x]

/-- Six polynomial velocity tables, each assigning three components to every labeled site. -/
def liftMode (x : ℝ) : Fin 6 → Sites 12 3 :=
  ![![![0, 16*x^2, 8*x*(x - 3)],
      ![0, 16*x^2, -8*x*(x - 3)],
      ![0, -16*x^2, 8*x*(x - 3)],
      ![0, -16*x^2, -8*x*(x - 3)],
      ![16*x^2, 8*x*(x - 3), 0],
      ![16*x^2, -8*x*(x - 3), 0],
      ![-16*x^2, 8*x*(x - 3), 0],
      ![-16*x^2, -8*x*(x - 3), 0],
      ![8*x*(x - 3), 0, 16*x^2],
      ![8*x*(x - 3), 0, -16*x^2],
      ![-8*x*(x - 3), 0, 16*x^2],
      ![-8*x*(x - 3), 0, -16*x^2]],
    ![![0, 2, 2],
      ![0, 2, -2],
      ![0, -2, 2],
      ![0, -2, -2],
      ![-2, 0, 0],
      ![-2, 0, 0],
      ![2, 0, 0],
      ![2, 0, 0],
      ![-2, 0, 0],
      ![-2, 0, 0],
      ![2, 0, 0],
      ![2, 0, 0]],
    ![![0, 2, -2],
      ![0, 2, 2],
      ![0, -2, -2],
      ![0, -2, 2],
      ![2, 4, 0],
      ![2, -4, 0],
      ![-2, 4, 0],
      ![-2, -4, 0],
      ![-2, 0, -4],
      ![-2, 0, 4],
      ![2, 0, -4],
      ![2, 0, 4]],
    ![![0, 12*(x + 1)^2, 4*(x - 1)*(x + 1)],
      ![0, -12*(x + 1)^2, 4*(x - 1)*(x + 1)],
      ![0, -12*(x + 1)^2, 4*(x - 1)*(x + 1)],
      ![0, 12*(x + 1)^2, 4*(x - 1)*(x + 1)],
      ![0, 0, -8*(x - 1)*(x + 1)],
      ![0, 0, -8*(x - 1)*(x + 1)],
      ![0, 0, -8*(x - 1)*(x + 1)],
      ![0, 0, -8*(x - 1)*(x + 1)],
      ![-24*(x + 1), 0, 4*(x - 1)*(x + 1)],
      ![24*(x + 1), 0, 4*(x - 1)*(x + 1)],
      ![24*(x + 1), 0, 4*(x - 1)*(x + 1)],
      ![-24*(x + 1), 0, 4*(x - 1)*(x + 1)]],
    ![![0, 4*(x - 1)*(x + 1), -24*(x + 1)],
      ![0, 4*(x - 1)*(x + 1), 24*(x + 1)],
      ![0, 4*(x - 1)*(x + 1), 24*(x + 1)],
      ![0, 4*(x - 1)*(x + 1), -24*(x + 1)],
      ![12*(x + 1)^2, 4*(x - 1)*(x + 1), 0],
      ![-12*(x + 1)^2, 4*(x - 1)*(x + 1), 0],
      ![-12*(x + 1)^2, 4*(x - 1)*(x + 1), 0],
      ![12*(x + 1)^2, 4*(x - 1)*(x + 1), 0],
      ![0, -8*(x - 1)*(x + 1), 0],
      ![0, -8*(x - 1)*(x + 1), 0],
      ![0, -8*(x - 1)*(x + 1), 0],
      ![0, -8*(x - 1)*(x + 1), 0]],
    ![![-8*(x - 1)*(x + 1), 0, 0],
      ![-8*(x - 1)*(x + 1), 0, 0],
      ![-8*(x - 1)*(x + 1), 0, 0],
      ![-8*(x - 1)*(x + 1), 0, 0],
      ![4*(x - 1)*(x + 1), -24*(x + 1), 0],
      ![4*(x - 1)*(x + 1), 24*(x + 1), 0],
      ![4*(x - 1)*(x + 1), 24*(x + 1), 0],
      ![4*(x - 1)*(x + 1), -24*(x + 1), 0],
      ![4*(x - 1)*(x + 1), 0, 12*(x + 1)^2],
      ![4*(x - 1)*(x + 1), 0, -12*(x + 1)^2],
      ![4*(x - 1)*(x + 1), 0, -12*(x + 1)^2],
      ![4*(x - 1)*(x + 1), 0, 12*(x + 1)^2]]]

end Observations.Spectrum
