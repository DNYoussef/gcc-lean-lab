import Observations.Directions

/-!
# A difference inside the middle brace pair

Use the difference between braces two and three. Their ends are sites four and six, then five
and seven. The other four entries have zero weight. The lift gives zero rate on those four bars
and opposite rates on the selected pair.

The active coefficient is 96 times the square of the sum of x and one. At x equal to minus one
the lift and its rates vanish. No nonzero response is inferred from the positivity of its
denominator alone.

The first 24 bar equations define the allowed velocities. The proof of
`adjoint4` writes the difference of two linear forms, after a common positive
scaling, as a combination of those equations. The row space principle is in
[Strang2023, Sec. 3.5]. Compare the transpose identity for elongation rates in
[PellegrinoCalladine1986, (6)-(7)] with the half squared distance rates here.

The local pairing is the coordinate version of the identity in
[DupuisMacbeth2021, LinearMap.adjoint_inner_left], with the denominator
included in the lift. Theorem 3.2 of [Schulze2009] explains why symmetry
can guide the choice of patterns. Here `base4` and `effect4` verify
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

/-- On any unbraced flex, pairing with lift 4 gives its denominator
times the difference of brace rates (two minus three). -/
theorem adjoint4 (x : ℝ) (u : Sites 12 3)
    (hu : u ∈ LinearMap.ker (rigidity (frame x) unbraced)) :
    pairing (liftMode x 4) u = den x 4 * ∑ i, pattern 4 i * strain x u i := by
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
  change ((0)*u 0 0 + (4*(x - 1)*(x + 1))*u 0 1 + (-24*(x + 1))*u 0 2 +
      ((0)*u 1 0 + (4*(x - 1)*(x + 1))*u 1 1 + (24*(x + 1))*u 1 2 +
      ((0)*u 2 0 + (4*(x - 1)*(x + 1))*u 2 1 + (24*(x + 1))*u 2 2 +
      ((0)*u 3 0 + (4*(x - 1)*(x + 1))*u 3 1 + (-24*(x + 1))*u 3 2 +
      ((12*(x + 1)^2)*u 4 0 + (4*(x - 1)*(x + 1))*u 4 1 + (0)*u 4 2 +
      ((-12*(x + 1)^2)*u 5 0 + (4*(x - 1)*(x + 1))*u 5 1 + (0)*u 5 2 +
      ((-12*(x + 1)^2)*u 6 0 + (4*(x - 1)*(x + 1))*u 6 1 + (0)*u 6 2 +
      ((12*(x + 1)^2)*u 7 0 + (4*(x - 1)*(x + 1))*u 7 1 + (0)*u 7 2 +
      ((0)*u 8 0 + (-8*(x - 1)*(x + 1))*u 8 1 + (0)*u 8 2 +
      ((0)*u 9 0 + (-8*(x - 1)*(x + 1))*u 9 1 + (0)*u 9 2 +
      ((0)*u 10 0 + (-8*(x - 1)*(x + 1))*u 10 1 + (0)*u 10 2 +
      ((0)*u 11 0 + (-8*(x - 1)*(x + 1))*u 11 1 + (0)*u 11 2)))))))))))) = (5*x^2 + 2*x + 17) * (
    ((0)*(((0) - (0))*(u 0 0 - u 2 0) + ((2) - (-2))*(u 0 1 - u 2 1) + ((x + 1) - (x + 1))*(u 0 2 - u 2 2)) +
      ((0)*(((0) - (0))*(u 1 0 - u 3 0) + ((2) - (-2))*(u 1 1 - u 3 1) + ((-(x+1)) - (-(x+1)))*(u 1 2 - u 3 2)) +
      ((1)*(((2) - (-2))*(u 4 0 - u 6 0) + ((x + 1) - (x + 1))*(u 4 1 - u 6 1) + ((0) - (0))*(u 4 2 - u 6 2)) +
      ((-1)*(((2) - (-2))*(u 5 0 - u 7 0) + ((-(x+1)) - (-(x+1)))*(u 5 1 - u 7 1) + ((0) - (0))*(u 5 2 - u 7 2)) +
      ((0)*(((x + 1) - (x + 1))*(u 8 0 - u 9 0) + ((0) - (0))*(u 8 1 - u 9 1) + ((2) - (-2))*(u 8 2 - u 9 2)) +
      ((0)*(((-(x+1)) - (-(x+1)))*(u 10 0 - u 11 0) + ((0) - (0))*(u 10 1 - u 11 1) + ((2) - (-2))*(u 10 2 - u 11 2)))))))))
  -- The auxiliary factor of x squared plus three is positive for all real x.
  apply mul_left_cancel₀ (by positivity : (x^2+3:ℝ) ≠ 0)
  -- The middle group of eight multipliers contains the factor x minus one, so this whole group
  -- drops out at x equal to one.
  linear_combination
    ((-(2*(x + 1)*(x^2 - 2*x + 13)))*e0 +
      ((-(2*(x + 1)*(x^2 - 2*x + 13)))*e1 +
      ((-(-2*(x + 1)*(x^2 - 2*x + 13)))*e2 +
      ((-(-2*(x + 1)*(x^2 - 2*x + 13)))*e3 +
      ((-(2*(x + 1)*(x^2 - 2*x + 13)))*e4 +
      ((-(2*(x + 1)*(x^2 - 2*x + 13)))*e5 +
      ((-(-2*(x + 1)*(x^2 - 2*x + 13)))*e6 +
      ((-(-2*(x + 1)*(x^2 - 2*x + 13)))*e7 +
      ((-(-4*(x - 1)*(x^2 - x + 8)))*e8 +
      ((-(-4*(x - 1)*(x^2 - x + 8)))*e9 +
      ((-(4*(x - 1)*(x^2 - x + 8)))*e10 +
      ((-(4*(x - 1)*(x^2 - x + 8)))*e11 +
      ((-(-4*(x - 1)*(x^2 - x + 8)))*e12 +
      ((-(-4*(x - 1)*(x^2 - x + 8)))*e13 +
      ((-(4*(x - 1)*(x^2 - x + 8)))*e14 +
      ((-(4*(x - 1)*(x^2 - x + 8)))*e15 +
      ((-(-2*(x - 5)*(x - 1)*(x + 1)))*e16 +
      ((-(-2*(x - 5)*(x - 1)*(x + 1)))*e17 +
      ((-(2*(x - 5)*(x - 1)*(x + 1)))*e18 +
      ((-(2*(x - 5)*(x - 1)*(x + 1)))*e19 +
      ((-(-2*(x - 5)*(x - 1)*(x + 1)))*e20 +
      ((-(-2*(x - 5)*(x - 1)*(x + 1)))*e21 +
      ((-(2*(x - 5)*(x - 1)*(x + 1)))*e22 +
      ((-(2*(x - 5)*(x - 1)*(x + 1)))*e23))))))))))))))))))))))))

/-- Lift 4 gives zero rate on each of the first 24 bars. -/
theorem base4 (x : ℝ) : liftMode x 4 ∈ LinearMap.ker (rigidity (frame x) unbraced) := by
  rw [flex_iff]
  intro j
  rw [rate, Fin.sum_univ_three]
  fin_cases j
  · change ((0) - (2))*((0) - (12*(x + 1)^2)) + ((2) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (0))*((-24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (2))*((0) - (12*(x + 1)^2)) + ((2) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (0))*((24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (2))*((0) - (-12*(x + 1)^2)) + ((-2) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (0))*((24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (2))*((0) - (-12*(x + 1)^2)) + ((-2) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (0))*((-24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (-2))*((0) - (-12*(x + 1)^2)) + ((2) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (0))*((-24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (-2))*((0) - (-12*(x + 1)^2)) + ((2) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (0))*((24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (-2))*((0) - (12*(x + 1)^2)) + ((-2) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (0))*((24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (-2))*((0) - (12*(x + 1)^2)) + ((-2) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (0))*((-24*(x + 1)) - (0)) = 0
    ring
  · change ((2) - (x + 1))*((12*(x + 1)^2) - (0)) + ((x + 1) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((0) - (2))*((0) - (0)) = 0
    ring
  · change ((2) - (x + 1))*((12*(x + 1)^2) - (0)) + ((x + 1) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((0) - (-2))*((0) - (0)) = 0
    ring
  · change ((2) - (x + 1))*((-12*(x + 1)^2) - (0)) + ((-(x+1)) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((0) - (2))*((0) - (0)) = 0
    ring
  · change ((2) - (x + 1))*((-12*(x + 1)^2) - (0)) + ((-(x+1)) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((0) - (-2))*((0) - (0)) = 0
    ring
  · change ((-2) - (-(x+1)))*((-12*(x + 1)^2) - (0)) + ((x + 1) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((0) - (2))*((0) - (0)) = 0
    ring
  · change ((-2) - (-(x+1)))*((-12*(x + 1)^2) - (0)) + ((x + 1) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((0) - (-2))*((0) - (0)) = 0
    ring
  · change ((-2) - (-(x+1)))*((12*(x + 1)^2) - (0)) + ((-(x+1)) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((0) - (2))*((0) - (0)) = 0
    ring
  · change ((-2) - (-(x+1)))*((12*(x + 1)^2) - (0)) + ((-(x+1)) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((0) - (-2))*((0) - (0)) = 0
    ring
  · change ((0) - (x + 1))*((0) - (0)) + ((2) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((x + 1) - (2))*((-24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (x + 1))*((0) - (0)) + ((2) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((-(x+1)) - (-2))*((24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (x + 1))*((0) - (0)) + ((-2) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((x + 1) - (2))*((24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (x + 1))*((0) - (0)) + ((-2) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((-(x+1)) - (-2))*((-24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (-(x+1)))*((0) - (0)) + ((2) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((x + 1) - (2))*((-24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (-(x+1)))*((0) - (0)) + ((2) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((-(x+1)) - (-2))*((24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (-(x+1)))*((0) - (0)) + ((-2) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((x + 1) - (2))*((24*(x + 1)) - (0)) = 0
    ring
  · change ((0) - (-(x+1)))*((0) - (0)) + ((-2) - (0))*((4*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((-(x+1)) - (-2))*((-24*(x + 1)) - (0)) = 0
    ring

/-- Only the middle pair can have nonzero rate. The rate on brace
three is the negative of the rate on brace two. -/
theorem effect4 (x : ℝ) (i : Fin 6) :
    strain x (liftMode x 4) i = num x 4 * pattern 4 i := by
  change rate (frame x) (liftMode x 4) (bars (Fin.natAdd 24 i)).1
    (bars (Fin.natAdd 24 i)).2 = _
  rw [rate, Fin.sum_univ_three]
  -- Test the last six bars in order, using labels offset by 24.
  fin_cases i
  · change ((0) - (0))*((0) - (0)) + ((2) - (-2))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((x + 1) - (x + 1))*((-24*(x + 1)) - (24*(x + 1))) = (96*(x + 1)^2)*(0)
    ring
  · change ((0) - (0))*((0) - (0)) + ((2) - (-2))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((-(x+1)) - (-(x+1)))*((24*(x + 1)) - (-24*(x + 1))) = (96*(x + 1)^2)*(0)
    ring
  · change ((2) - (-2))*((12*(x + 1)^2) - (-12*(x + 1)^2)) + ((x + 1) - (x + 1))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((0) - (0))*((0) - (0)) = (96*(x + 1)^2)*(1)
    ring
  · change ((2) - (-2))*((-12*(x + 1)^2) - (12*(x + 1)^2)) + ((-(x+1)) - (-(x+1)))*((4*(x - 1)*(x + 1)) - (4*(x - 1)*(x + 1))) + ((0) - (0))*((0) - (0)) = (96*(x + 1)^2)*(-1)
    ring
  · change ((x + 1) - (x + 1))*((0) - (0)) + ((0) - (0))*((-8*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((2) - (-2))*((0) - (0)) = (96*(x + 1)^2)*(0)
    ring
  · change ((-(x+1)) - (-(x+1)))*((0) - (0)) + ((0) - (0))*((-8*(x - 1)*(x + 1)) - (-8*(x - 1)*(x + 1))) + ((2) - (-2))*((0) - (0)) = (96*(x + 1)^2)*(0)
    ring

end Observations.Spectrum
