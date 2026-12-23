import Observations.Directions

/-!
# A difference inside the last brace pair

The final contrast subtracts brace five from brace four. These bars join sites eight and nine,
then ten and eleven. Their bar rates give the final two readings. The first four brace rates
vanish.

The coefficient is 96 times the square of the sum of x and one. Consequently all six rates
vanish when x equals minus one. The argument uses bar labels and remains valid when sites
coincide.

The first 24 bar equations define the allowed velocities. The proof of
`adjoint5` writes the difference of two linear forms, after a common positive
scaling, as a combination of those equations. The row space principle is in
[Strang2023, Sec. 3.5]. Compare the transpose identity for elongation rates in
[PellegrinoCalladine1986, (6)-(7)] with the half squared distance rates here.

The local pairing is the coordinate version of the identity in
[DupuisMacbeth2021, LinearMap.adjoint_inner_left], with the denominator
included in the lift. Theorem 3.2 of [Schulze2009] explains why symmetry
can guide the choice of patterns. Here `base5` and `effect5` verify
the actual row for every real parameter by direct substitution.

References
[PellegrinoCalladine1986] S. Pellegrino and C. R. Calladine, Matrix Analysis of Statically and
Kinematically Indeterminate Frameworks, Int. J. Solids Structures 22, 1986,
doi:10.1016/0020-7683(86)90014-4.
[Strang2023] G. Strang, Introduction to Linear Algebra, Sixth edition, Wellesley-Cambridge
Press, 2023, isbn:9781733146678.
[DupuisMacbeth2021] F. Dupuis and H. Macbeth, Mathlib.Analysis.InnerProductSpace.Adjoint, Lean
Mathlib, file copyright, 2021.
[Schulze2009] B. Schulze, Block-diagonalized rigidity matrices of symmetric frameworks and
applications, preprint v1, 2009, arXiv:0906.3377v1.
-/

noncomputable section
namespace Observations.Spectrum
open CrossMath CrossMath.Rigidity CrossMath.Struts

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

/-- On any unbraced flex, pairing with lift 5 gives its denominator
times the difference of brace rates (four minus five). -/
theorem adjoint5 (x : ℝ) (u : Sites 12 3)
    (hu : u ∈ LinearMap.ker (rigidity (frame x) unbraced)) :
    pairing (liftMode x 5) u = den x 5 * ∑ i, pattern 5 i * strain x u i := by
  rw [flex_iff] at hu
  simp only [rate, Fin.sum_univ_three] at hu
  -- Name all the base equations so the final linear combination can use each one by index.
  have e0 : ((0) - (2))*(u 0 0 - u 4 0) + ((2) - (x + 1))*(u 0 1 - u 4 1) + ((x + 1) - (0))*(u 0 2 - u 4 2) = 0 := hu 0
  have e1 : ((0) - (2))*(u 1 0 - u 4 0) + ((2) - (x + 1))*(u 1 1 - u 4 1) + ((-(x+1)) - (0))*(u 1 2 - u 4 2) = 0 := hu 1
  have e2 : ((0) - (2))*(u 2 0 - u 5 0) + ((-2) - (-(x+1)))*(u 2 1 - u 5 1) + ((x + 1) - (0))*(u 2 2 - u 5 2) = 0 := hu 2
  have e3 : ((0) - (2))*(u 3 0 - u 5 0) + ((-2) - (-(x+1)))*(u 3 1 - u 5 1) + ((-(x+1)) - (0))*(u 3 2 - u 5 2) = 0 := hu 3
  have e4 : ((0) - (-2))*(u 0 0 - u 6 0) + ((2) - (x + 1))*(u 0 1 - u 6 1) + ((x + 1) - (0))*(u 0 2 - u 6 2) = 0 := hu 4
  have e5 : ((0) - (-2))*(u 1 0 - u 6 0) + ((2) - (x + 1))*(u 1 1 - u 6 1) + ((-(x+1)) - (0))*(u 1 2 - u 6 2) = 0 := hu 5
  have e6 : ((0) - (-2))*(u 2 0 - u 7 0) + ((-2) - (-(x+1)))*(u 2 1 - u 7 1) + ((x + 1) - (0))*(u 2 2 - u 7 2) = 0 := hu 6
  have e7 : ((0) - (-2))*(u 3 0 - u 7 0) + ((-2) - (-(x+1)))*(u 3 1 - u 7 1) + ((-(x+1)) - (0))*(u 3 2 - u 7 2) = 0 := hu 7
  have e8 : ((2) - (x + 1))*(u 4 0 - u 8 0) + ((x + 1) - (0))*(u 4 1 - u 8 1) + ((0) - (2))*(u 4 2 - u 8 2) = 0 := hu 8
  have e9 : ((2) - (x + 1))*(u 4 0 - u 9 0) + ((x + 1) - (0))*(u 4 1 - u 9 1) + ((0) - (-2))*(u 4 2 - u 9 2) = 0 := hu 9
  have e10 : ((2) - (x + 1))*(u 5 0 - u 8 0) + ((-(x+1)) - (0))*(u 5 1 - u 8 1) + ((0) - (2))*(u 5 2 - u 8 2) = 0 := hu 10
  have e11 : ((2) - (x + 1))*(u 5 0 - u 9 0) + ((-(x+1)) - (0))*(u 5 1 - u 9 1) + ((0) - (-2))*(u 5 2 - u 9 2) = 0 := hu 11
  have e12 : ((-2) - (-(x+1)))*(u 6 0 - u 10 0) + ((x + 1) - (0))*(u 6 1 - u 10 1) + ((0) - (2))*(u 6 2 - u 10 2) = 0 := hu 12
  have e13 : ((-2) - (-(x+1)))*(u 6 0 - u 11 0) + ((x + 1) - (0))*(u 6 1 - u 11 1) + ((0) - (-2))*(u 6 2 - u 11 2) = 0 := hu 13
  have e14 : ((-2) - (-(x+1)))*(u 7 0 - u 10 0) + ((-(x+1)) - (0))*(u 7 1 - u 10 1) + ((0) - (2))*(u 7 2 - u 10 2) = 0 := hu 14
  have e15 : ((-2) - (-(x+1)))*(u 7 0 - u 11 0) + ((-(x+1)) - (0))*(u 7 1 - u 11 1) + ((0) - (-2))*(u 7 2 - u 11 2) = 0 := hu 15
  have e16 : ((0) - (x + 1))*(u 0 0 - u 8 0) + ((2) - (0))*(u 0 1 - u 8 1) + ((x + 1) - (2))*(u 0 2 - u 8 2) = 0 := hu 16
  have e17 : ((0) - (x + 1))*(u 1 0 - u 9 0) + ((2) - (0))*(u 1 1 - u 9 1) + ((-(x+1)) - (-2))*(u 1 2 - u 9 2) = 0 := hu 17
  have e18 : ((0) - (x + 1))*(u 2 0 - u 8 0) + ((-2) - (0))*(u 2 1 - u 8 1) + ((x + 1) - (2))*(u 2 2 - u 8 2) = 0 := hu 18
  have e19 : ((0) - (x + 1))*(u 3 0 - u 9 0) + ((-2) - (0))*(u 3 1 - u 9 1) + ((-(x+1)) - (-2))*(u 3 2 - u 9 2) = 0 := hu 19
  have e20 : ((0) - (-(x+1)))*(u 0 0 - u 10 0) + ((2) - (0))*(u 0 1 - u 10 1) + ((x + 1) - (2))*(u 0 2 - u 10 2) = 0 := hu 20
  have e21 : ((0) - (-(x+1)))*(u 1 0 - u 11 0) + ((2) - (0))*(u 1 1 - u 11 1) + ((-(x+1)) - (-2))*(u 1 2 - u 11 2) = 0 := hu 21
  have e22 : ((0) - (-(x+1)))*(u 2 0 - u 10 0) + ((-2) - (0))*(u 2 1 - u 10 1) + ((x + 1) - (2))*(u 2 2 - u 10 2) = 0 := hu 22
  have e23 : ((0) - (-(x+1)))*(u 3 0 - u 11 0) + ((-2) - (0))*(u 3 1 - u 11 1) + ((-(x+1)) - (-2))*(u 3 2 - u 11 2) = 0 := hu 23
  simp only [pairing, Fin.sum_univ_three, strain, rigidity, LinearMap.coe_mk, AddHom.coe_mk, rate]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change ((-8*(x - 1)*(x + 1))*u 0 0 + (0)*u 0 1 + (0)*u 0 2 +
      ((-8*(x - 1)*(x + 1))*u 1 0 + (0)*u 1 1 + (0)*u 1 2 +
      ((-8*(x - 1)*(x + 1))*u 2 0 + (0)*u 2 1 + (0)*u 2 2 +
      ((-8*(x - 1)*(x + 1))*u 3 0 + (0)*u 3 1 + (0)*u 3 2 +
      ((4*(x - 1)*(x + 1))*u 4 0 + (-24*(x + 1))*u 4 1 + (0)*u 4 2 +
      ((4*(x - 1)*(x + 1))*u 5 0 + (24*(x + 1))*u 5 1 + (0)*u 5 2 +
      ((4*(x - 1)*(x + 1))*u 6 0 + (24*(x + 1))*u 6 1 + (0)*u 6 2 +
      ((4*(x - 1)*(x + 1))*u 7 0 + (-24*(x + 1))*u 7 1 + (0)*u 7 2 +
      ((4*(x - 1)*(x + 1))*u 8 0 + (0)*u 8 1 + (12*(x + 1)^2)*u 8 2 +
      ((4*(x - 1)*(x + 1))*u 9 0 + (0)*u 9 1 + (-12*(x + 1)^2)*u 9 2 +
      ((4*(x - 1)*(x + 1))*u 10 0 + (0)*u 10 1 + (-12*(x + 1)^2)*u 10 2 +
      ((4*(x - 1)*(x + 1))*u 11 0 + (0)*u 11 1 + (12*(x + 1)^2)*u 11 2)))))))))))) = (5*x^2 + 2*x + 17) * (
    ((0)*(((0) - (0))*(u 0 0 - u 2 0) + ((2) - (-2))*(u 0 1 - u 2 1) + ((x + 1) - (x + 1))*(u 0 2 - u 2 2)) +
      ((0)*(((0) - (0))*(u 1 0 - u 3 0) + ((2) - (-2))*(u 1 1 - u 3 1) + ((-(x+1)) - (-(x+1)))*(u 1 2 - u 3 2)) +
      ((0)*(((2) - (-2))*(u 4 0 - u 6 0) + ((x + 1) - (x + 1))*(u 4 1 - u 6 1) + ((0) - (0))*(u 4 2 - u 6 2)) +
      ((0)*(((2) - (-2))*(u 5 0 - u 7 0) + ((-(x+1)) - (-(x+1)))*(u 5 1 - u 7 1) + ((0) - (0))*(u 5 2 - u 7 2)) +
      ((1)*(((x + 1) - (x + 1))*(u 8 0 - u 9 0) + ((0) - (0))*(u 8 1 - u 9 1) + ((2) - (-2))*(u 8 2 - u 9 2)) +
      ((-1)*(((-(x+1)) - (-(x+1)))*(u 10 0 - u 11 0) + ((0) - (0))*(u 10 1 - u 11 1) + ((2) - (-2))*(u 10 2 - u 11 2)))))))))
  -- The auxiliary factor of x squared plus three is positive for all real x.
  apply mul_left_cancel₀ (by positivity : (x^2+3:ℝ) ≠ 0)
  -- The final eight multipliers all vanish at x equal to one. The positive cancellation factor
  -- still applies there.
  linear_combination
    ((-(-2*(x - 5)*(x - 1)*(x + 1)))*e0 +
      ((-(-2*(x - 5)*(x - 1)*(x + 1)))*e1 +
      ((-(-2*(x - 5)*(x - 1)*(x + 1)))*e2 +
      ((-(-2*(x - 5)*(x - 1)*(x + 1)))*e3 +
      ((-(2*(x - 5)*(x - 1)*(x + 1)))*e4 +
      ((-(2*(x - 5)*(x - 1)*(x + 1)))*e5 +
      ((-(2*(x - 5)*(x - 1)*(x + 1)))*e6 +
      ((-(2*(x - 5)*(x - 1)*(x + 1)))*e7 +
      ((-(2*(x + 1)*(x^2 - 2*x + 13)))*e8 +
      ((-(2*(x + 1)*(x^2 - 2*x + 13)))*e9 +
      ((-(2*(x + 1)*(x^2 - 2*x + 13)))*e10 +
      ((-(2*(x + 1)*(x^2 - 2*x + 13)))*e11 +
      ((-(-2*(x + 1)*(x^2 - 2*x + 13)))*e12 +
      ((-(-2*(x + 1)*(x^2 - 2*x + 13)))*e13 +
      ((-(-2*(x + 1)*(x^2 - 2*x + 13)))*e14 +
      ((-(-2*(x + 1)*(x^2 - 2*x + 13)))*e15 +
      ((-(-4*(x - 1)*(x^2 - x + 8)))*e16 +
      ((-(-4*(x - 1)*(x^2 - x + 8)))*e17 +
      ((-(-4*(x - 1)*(x^2 - x + 8)))*e18 +
      ((-(-4*(x - 1)*(x^2 - x + 8)))*e19 +
      ((-(4*(x - 1)*(x^2 - x + 8)))*e20 +
      ((-(4*(x - 1)*(x^2 - x + 8)))*e21 +
      ((-(4*(x - 1)*(x^2 - x + 8)))*e22 +
      ((-(4*(x - 1)*(x^2 - x + 8)))*e23))))))))))))))))))))))))

/-- Lift 5 gives zero rate on each of the first 24 bars. -/
theorem base5 (x : ℝ) : liftMode x 5 ∈ LinearMap.ker (rigidity (frame x) unbraced) := by
  rw [flex_iff]
  intro j
  rw [rate, Fin.sum_univ_three]
  fin_cases j
  · change ((0) - (2))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((2) - (x + 1))*((0) - (-24*(x + 1))) + ((x + 1) - (0))*((0) - (0)) = 0
    ring
  · change ((0) - (2))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((2) - (x + 1))*((0) - (-24*(x + 1))) + ((-(x+1)) - (0))*((0) - (0)) = 0
    ring
  · change ((0) - (2))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-2) - (-(x+1)))*((0) - (24*(x + 1))) + ((x + 1) - (0))*((0) - (0)) = 0
    ring
  · change ((0) - (2))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-2) - (-(x+1)))*((0) - (24*(x + 1))) + ((-(x+1)) - (0))*((0) - (0)) = 0
    ring
  · change ((0) - (-2))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((2) - (x + 1))*((0) - (24*(x + 1))) + ((x + 1) - (0))*((0) - (0)) = 0
    ring
  · change ((0) - (-2))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((2) - (x + 1))*((0) - (24*(x + 1))) + ((-(x+1)) - (0))*((0) - (0)) = 0
    ring
  · change ((0) - (-2))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-2) - (-(x+1)))*((0) - (-24*(x + 1))) + ((x + 1) - (0))*((0) - (0)) = 0
    ring
  · change ((0) - (-2))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-2) - (-(x+1)))*((0) - (-24*(x + 1))) + ((-(x+1)) - (0))*((0) - (0)) = 0
    ring
  · change ((2) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (0))*((-24*(x + 1)) - (0)) + ((0) - (2))*((0) - (12*(x + 1)^2)) = 0
    ring
  · change ((2) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (0))*((-24*(x + 1)) - (0)) + ((0) - (-2))*((0) - (-12*(x + 1)^2)) = 0
    ring
  · change ((2) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (0))*((24*(x + 1)) - (0)) + ((0) - (2))*((0) - (12*(x + 1)^2)) = 0
    ring
  · change ((2) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (0))*((24*(x + 1)) - (0)) + ((0) - (-2))*((0) - (-12*(x + 1)^2)) = 0
    ring
  · change ((-2) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (0))*((24*(x + 1)) - (0)) + ((0) - (2))*((0) - (-12*(x + 1)^2)) = 0
    ring
  · change ((-2) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (0))*((24*(x + 1)) - (0)) + ((0) - (-2))*((0) - (12*(x + 1)^2)) = 0
    ring
  · change ((-2) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (0))*((-24*(x + 1)) - (0)) + ((0) - (2))*((0) - (-12*(x + 1)^2)) = 0
    ring
  · change ((-2) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (0))*((-24*(x + 1)) - (0)) + ((0) - (-2))*((0) - (12*(x + 1)^2)) = 0
    ring
  · change ((0) - (x + 1))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((2) - (0))*((0) - (0)) + ((x + 1) - (2))*((0) - (12*(x + 1)^2)) = 0
    ring
  · change ((0) - (x + 1))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((2) - (0))*((0) - (0)) + ((-(x+1)) - (-2))*((0) - (-12*(x + 1)^2)) = 0
    ring
  · change ((0) - (x + 1))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-2) - (0))*((0) - (0)) + ((x + 1) - (2))*((0) - (12*(x + 1)^2)) = 0
    ring
  · change ((0) - (x + 1))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-2) - (0))*((0) - (0)) + ((-(x+1)) - (-2))*((0) - (-12*(x + 1)^2)) = 0
    ring
  · change ((0) - (-(x+1)))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((2) - (0))*((0) - (0)) + ((x + 1) - (2))*((0) - (-12*(x + 1)^2)) = 0
    ring
  · change ((0) - (-(x+1)))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((2) - (0))*((0) - (0)) + ((-(x+1)) - (-2))*((0) - (12*(x + 1)^2)) = 0
    ring
  · change ((0) - (-(x+1)))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-2) - (0))*((0) - (0)) + ((x + 1) - (2))*((0) - (-12*(x + 1)^2)) = 0
    ring
  · change ((0) - (-(x+1)))*((-8*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-2) - (0))*((0) - (0)) + ((-(x+1)) - (-2))*((0) - (12*(x + 1)^2)) = 0
    ring

/-- Only the last pair can respond. The rate on brace five is the negative of the rate on brace
four. -/
theorem effect5 (x : ℝ) (i : Fin 6) :
    strain x (liftMode x 5) i = num x 5 * pattern 5 i := by
  change rate (frame x) (liftMode x 5) (bars (Fin.natAdd 24 i)).1
    (bars (Fin.natAdd 24 i)).2 = _
  rw [rate, Fin.sum_univ_three]
  -- Test the last six bars in order, using labels offset by 24.
  fin_cases i
  · change ((0) - (0))*((-8*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((2) - (-2))*((0) - (0)) + ((x + 1) - (x + 1))*((0) - (0)) = (96*(x + 1)^2)*(0)
    ring
  · change ((0) - (0))*((-8*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((2) - (-2))*((0) - (0)) + ((-(x+1)) - (-(x+1)))*((0) - (0)) = (96*(x + 1)^2)*(0)
    ring
  · change ((2) - (-2))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (x + 1))*((-24*(x + 1)) - (24*(x + 1))) + ((0) - (0))*((0) - (0)) = (96*(x + 1)^2)*(0)
    ring
  · change ((2) - (-2))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (-(x+1)))*((24*(x + 1)) - (-24*(x + 1))) + ((0) - (0))*((0) - (0)) = (96*(x + 1)^2)*(0)
    ring
  · change ((x + 1) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((0) - (0))*((0) - (0)) + ((2) - (-2))*((12*(x + 1)^2) - (-12*(x + 1)^2)) = (96*(x + 1)^2)*(1)
    ring
  · change ((-(x+1)) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((0) - (0))*((0) - (0)) + ((2) - (-2))*((-12*(x + 1)^2) - (12*(x + 1)^2)) = (96*(x + 1)^2)*(-1)
    ring

end Observations.Spectrum
