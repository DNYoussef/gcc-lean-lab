import Observations.Directions

/-!
# The common brace response

Give all six additional bars weight one. The paired reading is their sum. Every component of the
lifted response is 128 times x squared. At x equal to zero the lift itself vanishes. That zero
table entry should not be used as a witness for the flex of Jessen's frame.

The three rectangles in [Izmestiev2017, Example 2.16] at parameter one half give the placement
at x equal to zero after scaling by two and relabeling. The coinciding roots in [Goldberg1980,
p. 37, (2)] concern the same geometry.

The first 24 bar equations define the allowed velocities. The proof of
`adjoint0` writes the difference of two linear forms, after a common positive
scaling, as a combination of those equations. The row space principle is in
[Strang2023, Sec. 3.5]. Compare the transpose identity for elongation rates in
[PellegrinoCalladine1986, (6)-(7)] with the half squared distance rates here.

The local pairing is the coordinate version of the identity in
[DupuisMacbeth2021, LinearMap.adjoint_inner_left], with the denominator
included in the lift. Theorem 3.2 of [Schulze2009] explains why symmetry
can guide the choice of patterns. Here `base0` and `effect0` verify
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
[Goldberg1980] M. Goldberg, The Stability of Buckled Icosahedral Structures, Structural Topology
5, 1980.
[Izmestiev2017] I. Izmestiev, Statics and kinematics of frameworks in Euclidean and
non-Euclidean geometry, preprint v1, 2017, arXiv:1707.02172v1.
-/

noncomputable section
namespace Observations.Spectrum
open CrossMath CrossMath.Rigidity CrossMath.Struts

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

/-- On any unbraced flex the velocity pairing with lift 0 equals its tabulated denominator times
the sum of all six brace rates. -/
theorem adjoint0 (x : ℝ) (u : Sites 12 3)
    (hu : u ∈ LinearMap.ker (rigidity (frame x) unbraced)) :
    pairing (liftMode x 0) u = den x 0 * ∑ i, pattern 0 i * strain x u i := by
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
  change ((0)*u 0 0 + (16*x^2)*u 0 1 + (8*x*(x - 3))*u 0 2 +
      ((0)*u 1 0 + (16*x^2)*u 1 1 + (-8*x*(x - 3))*u 1 2 +
      ((0)*u 2 0 + (-16*x^2)*u 2 1 + (8*x*(x - 3))*u 2 2 +
      ((0)*u 3 0 + (-16*x^2)*u 3 1 + (-8*x*(x - 3))*u 3 2 +
      ((16*x^2)*u 4 0 + (8*x*(x - 3))*u 4 1 + (0)*u 4 2 +
      ((16*x^2)*u 5 0 + (-8*x*(x - 3))*u 5 1 + (0)*u 5 2 +
      ((-16*x^2)*u 6 0 + (8*x*(x - 3))*u 6 1 + (0)*u 6 2 +
      ((-16*x^2)*u 7 0 + (-8*x*(x - 3))*u 7 1 + (0)*u 7 2 +
      ((8*x*(x - 3))*u 8 0 + (0)*u 8 1 + (16*x^2)*u 8 2 +
      ((8*x*(x - 3))*u 9 0 + (0)*u 9 1 + (-16*x^2)*u 9 2 +
      ((-8*x*(x - 3))*u 10 0 + (0)*u 10 1 + (16*x^2)*u 10 2 +
      ((-8*x*(x - 3))*u 11 0 + (0)*u 11 1 + (-16*x^2)*u 11 2)))))))))))) = (5*x^2 - 6*x + 9) * (
    ((1)*(((0) - (0))*(u 0 0 - u 2 0) + ((2) - (-2))*(u 0 1 - u 2 1) + ((x + 1) - (x + 1))*(u 0 2 - u 2 2)) +
      ((1)*(((0) - (0))*(u 1 0 - u 3 0) + ((2) - (-2))*(u 1 1 - u 3 1) + ((-(x+1)) - (-(x+1)))*(u 1 2 - u 3 2)) +
      ((1)*(((2) - (-2))*(u 4 0 - u 6 0) + ((x + 1) - (x + 1))*(u 4 1 - u 6 1) + ((0) - (0))*(u 4 2 - u 6 2)) +
      ((1)*(((2) - (-2))*(u 5 0 - u 7 0) + ((-(x+1)) - (-(x+1)))*(u 5 1 - u 7 1) + ((0) - (0))*(u 5 2 - u 7 2)) +
      ((1)*(((x + 1) - (x + 1))*(u 8 0 - u 9 0) + ((0) - (0))*(u 8 1 - u 9 1) + ((2) - (-2))*(u 8 2 - u 9 2)) +
      ((1)*(((-(x+1)) - (-(x+1)))*(u 10 0 - u 11 0) + ((0) - (0))*(u 10 1 - u 11 1) + ((2) - (-2))*(u 10 2 - u 11 2)))))))))
  -- The auxiliary factor of x squared plus three is positive for all real x.
  apply mul_left_cancel₀ (by positivity : (x^2+3:ℝ) ≠ 0)
  -- The same polynomial multiplies every row. Its factor of x squared plus three matches the
  -- extra common factor used here.
  linear_combination
    ((-(-2*(x - 3)*(x^2 + 3)))*e0 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e1 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e2 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e3 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e4 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e5 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e6 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e7 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e8 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e9 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e10 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e11 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e12 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e13 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e14 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e15 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e16 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e17 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e18 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e19 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e20 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e21 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e22 +
      ((-(-2*(x - 3)*(x^2 + 3)))*e23))))))))))))))))))))))))

/-- Lift 0 gives zero rate on each of the first 24 bars. -/
theorem base0 (x : ℝ) : liftMode x 0 ∈ LinearMap.ker (rigidity (frame x) unbraced) := by
  rw [flex_iff]
  intro j
  rw [rate, Fin.sum_univ_three]
  fin_cases j
  · change ((0) - (2))*((0) - (16*x^2)) + ((2) - (x + 1))*((16*x^2) - (8*x*(x - 3))) + ((x + 1) - (0))*((8*x*(x - 3)) - (0)) = 0
    ring
  · change ((0) - (2))*((0) - (16*x^2)) + ((2) - (x + 1))*((16*x^2) - (8*x*(x - 3))) + ((-(x+1)) - (0))*((-8*x*(x - 3)) - (0)) = 0
    ring
  · change ((0) - (2))*((0) - (16*x^2)) + ((-2) - (-(x+1)))*((-16*x^2) - (-8*x*(x - 3))) + ((x + 1) - (0))*((8*x*(x - 3)) - (0)) = 0
    ring
  · change ((0) - (2))*((0) - (16*x^2)) + ((-2) - (-(x+1)))*((-16*x^2) - (-8*x*(x - 3))) + ((-(x+1)) - (0))*((-8*x*(x - 3)) - (0)) = 0
    ring
  · change ((0) - (-2))*((0) - (-16*x^2)) + ((2) - (x + 1))*((16*x^2) - (8*x*(x - 3))) + ((x + 1) - (0))*((8*x*(x - 3)) - (0)) = 0
    ring
  · change ((0) - (-2))*((0) - (-16*x^2)) + ((2) - (x + 1))*((16*x^2) - (8*x*(x - 3))) + ((-(x+1)) - (0))*((-8*x*(x - 3)) - (0)) = 0
    ring
  · change ((0) - (-2))*((0) - (-16*x^2)) + ((-2) - (-(x+1)))*((-16*x^2) - (-8*x*(x - 3))) + ((x + 1) - (0))*((8*x*(x - 3)) - (0)) = 0
    ring
  · change ((0) - (-2))*((0) - (-16*x^2)) + ((-2) - (-(x+1)))*((-16*x^2) - (-8*x*(x - 3))) + ((-(x+1)) - (0))*((-8*x*(x - 3)) - (0)) = 0
    ring
  · change ((2) - (x + 1))*((16*x^2) - (8*x*(x - 3))) + ((x + 1) - (0))*((8*x*(x - 3)) - (0)) + ((0) - (2))*((0) - (16*x^2)) = 0
    ring
  · change ((2) - (x + 1))*((16*x^2) - (8*x*(x - 3))) + ((x + 1) - (0))*((8*x*(x - 3)) - (0)) + ((0) - (-2))*((0) - (-16*x^2)) = 0
    ring
  · change ((2) - (x + 1))*((16*x^2) - (8*x*(x - 3))) + ((-(x+1)) - (0))*((-8*x*(x - 3)) - (0)) + ((0) - (2))*((0) - (16*x^2)) = 0
    ring
  · change ((2) - (x + 1))*((16*x^2) - (8*x*(x - 3))) + ((-(x+1)) - (0))*((-8*x*(x - 3)) - (0)) + ((0) - (-2))*((0) - (-16*x^2)) = 0
    ring
  · change ((-2) - (-(x+1)))*((-16*x^2) - (-8*x*(x - 3))) + ((x + 1) - (0))*((8*x*(x - 3)) - (0)) + ((0) - (2))*((0) - (16*x^2)) = 0
    ring
  · change ((-2) - (-(x+1)))*((-16*x^2) - (-8*x*(x - 3))) + ((x + 1) - (0))*((8*x*(x - 3)) - (0)) + ((0) - (-2))*((0) - (-16*x^2)) = 0
    ring
  · change ((-2) - (-(x+1)))*((-16*x^2) - (-8*x*(x - 3))) + ((-(x+1)) - (0))*((-8*x*(x - 3)) - (0)) + ((0) - (2))*((0) - (16*x^2)) = 0
    ring
  · change ((-2) - (-(x+1)))*((-16*x^2) - (-8*x*(x - 3))) + ((-(x+1)) - (0))*((-8*x*(x - 3)) - (0)) + ((0) - (-2))*((0) - (-16*x^2)) = 0
    ring
  · change ((0) - (x + 1))*((0) - (8*x*(x - 3))) + ((2) - (0))*((16*x^2) - (0)) + ((x + 1) - (2))*((8*x*(x - 3)) - (16*x^2)) = 0
    ring
  · change ((0) - (x + 1))*((0) - (8*x*(x - 3))) + ((2) - (0))*((16*x^2) - (0)) + ((-(x+1)) - (-2))*((-8*x*(x - 3)) - (-16*x^2)) = 0
    ring
  · change ((0) - (x + 1))*((0) - (8*x*(x - 3))) + ((-2) - (0))*((-16*x^2) - (0)) + ((x + 1) - (2))*((8*x*(x - 3)) - (16*x^2)) = 0
    ring
  · change ((0) - (x + 1))*((0) - (8*x*(x - 3))) + ((-2) - (0))*((-16*x^2) - (0)) + ((-(x+1)) - (-2))*((-8*x*(x - 3)) - (-16*x^2)) = 0
    ring
  · change ((0) - (-(x+1)))*((0) - (-8*x*(x - 3))) + ((2) - (0))*((16*x^2) - (0)) + ((x + 1) - (2))*((8*x*(x - 3)) - (16*x^2)) = 0
    ring
  · change ((0) - (-(x+1)))*((0) - (-8*x*(x - 3))) + ((2) - (0))*((16*x^2) - (0)) + ((-(x+1)) - (-2))*((-8*x*(x - 3)) - (-16*x^2)) = 0
    ring
  · change ((0) - (-(x+1)))*((0) - (-8*x*(x - 3))) + ((-2) - (0))*((-16*x^2) - (0)) + ((x + 1) - (2))*((8*x*(x - 3)) - (16*x^2)) = 0
    ring
  · change ((0) - (-(x+1)))*((0) - (-8*x*(x - 3))) + ((-2) - (0))*((-16*x^2) - (0)) + ((-(x+1)) - (-2))*((-8*x*(x - 3)) - (-16*x^2)) = 0
    ring

/-- All six outputs are 128 times x squared, including zero when the lift vanishes. -/
theorem effect0 (x : ℝ) (i : Fin 6) :
    strain x (liftMode x 0) i = num x 0 * pattern 0 i := by
  change rate (frame x) (liftMode x 0) (bars (Fin.natAdd 24 i)).1
    (bars (Fin.natAdd 24 i)).2 = _
  rw [rate, Fin.sum_univ_three]
  -- Test the last six bars in order, using labels offset by 24.
  fin_cases i
  · change ((0) - (0))*((0) - (0)) + ((2) - (-2))*((16*x^2) - (-16*x^2)) + ((x + 1) - (x + 1))*((8*x*(x - 3)) - (8*x*(x - 3))) = (128*x^2)*(1)
    ring
  · change ((0) - (0))*((0) - (0)) + ((2) - (-2))*((16*x^2) - (-16*x^2)) + ((-(x+1)) - (-(x+1)))*((-8*x*(x - 3)) - (-8*x*(x - 3))) = (128*x^2)*(1)
    ring
  · change ((2) - (-2))*((16*x^2) - (-16*x^2)) + ((x + 1) - (x + 1))*((8*x*(x - 3)) - (8*x*(x - 3))) + ((0) - (0))*((0) - (0)) = (128*x^2)*(1)
    ring
  · change ((2) - (-2))*((16*x^2) - (-16*x^2)) + ((-(x+1)) - (-(x+1)))*((-8*x*(x - 3)) - (-8*x*(x - 3))) + ((0) - (0))*((0) - (0)) = (128*x^2)*(1)
    ring
  · change ((x + 1) - (x + 1))*((8*x*(x - 3)) - (8*x*(x - 3))) + ((0) - (0))*((0) - (0)) + ((2) - (-2))*((16*x^2) - (-16*x^2)) = (128*x^2)*(1)
    ring
  · change ((-(x+1)) - (-(x+1)))*((-8*x*(x - 3)) - (-8*x*(x - 3))) + ((0) - (0))*((0) - (0)) + ((2) - (-2))*((16*x^2) - (-16*x^2)) = (128*x^2)*(1)
    ring

end Observations.Spectrum
