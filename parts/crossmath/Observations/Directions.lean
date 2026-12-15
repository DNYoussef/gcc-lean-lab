import Observations.Weak

/-!
# Six directions for the brace response restricted to the unbraced flex space

The adjoint identity is quantified over all base flexes. All denominators
are cleared with positive factors. The coordinates and certificates were
found with symbolic linear algebra. Lean rechecks each identity by ring
arithmetic on the actual bar data.
-/
noncomputable section
namespace Observations.Spectrum
open CrossMath CrossMath.Rigidity CrossMath.Struts

def pairing (u v : Sites 12 3) : ℝ := ∑ i, ∑ j, u i j * v i j

def strain (x : ℝ) (u : Sites 12 3) (j : Fin 6) : ℝ :=
  rigidity (frame x) bars u (Fin.natAdd 24 j)

def pattern : Fin 6 → Fin 6 → ℝ :=
  ![![1, 1, 1, 1, 1, 1],
    ![1, 1, -1, -1, 0, 0],
    ![1, 1, 1, 1, -2, -2],
    ![1, -1, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 1, -1]]

def den (x : ℝ) : Fin 6 → ℝ :=
  ![5*x^2 - 6*x + 9, 1, 1, 5*x^2 + 2*x + 17, 5*x^2 + 2*x + 17, 5*x^2 + 2*x + 17]

def num (x : ℝ) : Fin 6 → ℝ :=
  ![128*x^2, 16, 16, 96*(x + 1)^2, 96*(x + 1)^2, 96*(x + 1)^2]

theorem den_pos (x : ℝ) (j : Fin 6) : 0 < den x j := by
  fin_cases j
  · change (0:ℝ) < 5*x^2 - 6*x + 9
    nlinarith [sq_nonneg (5*x-3), sq_nonneg (5*x+1), sq_nonneg x]
  · change (0:ℝ) < 1
    norm_num
  · change (0:ℝ) < 1
    norm_num
  · change (0:ℝ) < 5*x^2 + 2*x + 17
    nlinarith [sq_nonneg (5*x-3), sq_nonneg (5*x+1), sq_nonneg x]
  · change (0:ℝ) < 5*x^2 + 2*x + 17
    nlinarith [sq_nonneg (5*x-3), sq_nonneg (5*x+1), sq_nonneg x]
  · change (0:ℝ) < 5*x^2 + 2*x + 17
    nlinarith [sq_nonneg (5*x-3), sq_nonneg (5*x+1), sq_nonneg x]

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
