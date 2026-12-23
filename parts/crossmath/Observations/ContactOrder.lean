import Observations.Joint

/-!
# Contact along lines and curved approaches

On a line parameterized by d times a fixed nonzero vector, the local
rigidity discriminant has contact of order at most three. Curved paths
with the same limiting direction can attain arbitrarily high order.
This concerns the discriminant itself. It says nothing about physical
equilibrium or flexes at finite strain.

Here order means the exponent of the first nonzero term after substituting
a path into the singularity polynomial. Compare the convention in
[EinEtAl2004, p. 1, footnote 1]. The underlying rigidity condition is related
to [WhiteWhiteley1983, Theorem 3.13 and Lemma 4.3]. Higher-order flexibility
as in [Tachi2024, Definition 2] instead concerns the changes in bar lengths.

For a line in a nonzero direction, `transverse` gives the three coefficients.
Canceling the first forces v to equal twice w. Canceling the second as well
leaves a nonzero third coefficient by `third`. Such a line therefore falls
short of the condition on p. 5 of [Katz2014], which requires the third
derivative itself to vanish.

A varying direction changes the answer. With c nonnegative and d nonnegative,
`prescribe` gives exactly c times d raised to the exponent k plus two. When k is positive
the first component divided by d for d positive has a limit independent of c,
by `tangent_limit` and the quotient rule for continuity [Kudryashov2020].
At d positive, c equal to zero stays singular while c positive gives rigidity.
Only the limiting-direction assertion needs k positive.

References
[WhiteWhiteley1983] N. L. White and W. Whiteley, The Algebraic Geometry of Stresses in
Frameworks, SIAM J. Algebraic Discrete Methods 4, 1983, doi:10.1137/0604049.
[EinEtAl2004] L. Ein, R. Lazarsfeld and M. Mustata, Contact Loci in Arc Spaces, preprint v4,
2004, arXiv:math/0303268v4.
[Katz2014] N. H. Katz, The flecnode polynomial: a central object in incidence geometry, preprint
v1, 2014, arXiv:1404.3412v1.
[Tachi2024] T. Tachi, A Proper Definition of Higher Order Rigidity, preprint v1, 2024,
arXiv:2410.15541v1.
[Kudryashov2020] Y. Kudryashov, Mathlib.Topology.Algebra.GroupWithZero, Lean Mathlib, file
copyright, 2020.
-/
noncomputable section
namespace Observations.Joint
open CrossMath CrossMath.Rigidity CrossMath.Struts Filter Topology Real

/-- Collect the linear, quadratic and cubic terms along a line through the singular point. -/
theorem transverse (u v w d : ℝ) :
    cubic (u*d) (v*d) (w*d) =
      72*(v-2*w)*d + (34*u^2 + 38*v^2 - 116*v*w - 10*w^2)*d^2 +
      (11*u^2*v + 23*u^2*w + 5*v^3 - 21*v^2*w - v*w^2 + w^3)*d^3 := by
  unfold cubic
  ring

/-- Specialize to the plane where the linear coefficient vanishes. -/
theorem tangent (u w d : ℝ) :
    cubic (u*d) (2*w*d) (w*d) =
      (34*u^2-90*w^2)*d^2 + 45*w*(u^2-w^2)*d^3 := by
  unfold cubic
  ring

/-- On a tangent direction with zero quadratic term and nonzero w, the cubic coefficient
survives. -/
theorem third {u w : ℝ} (h : 17*u^2 = 45*w^2) (hw : w ≠ 0) :
    45*w*(u^2-w^2) ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (by norm_num) hw)
  intro he
  have hp := sq_pos_of_ne_zero hw
  linarith

/-- Exhibit lines with first nonzero terms of degree one, two and three. -/
theorem line_examples (d : ℝ) :
    cubic 0 d 0 = d*(72+38*d+5*d^2) ∧
    cubic d 0 0 = 34*d^2 ∧
    cubic (√(45/17)*d) (2*d) d = 1260/17*d^3 := by
  refine ⟨by unfold cubic; ring, by unfold cubic; ring, ?_⟩
  -- Use a tangent direction that cancels the entire quadratic coefficient.
  have h := tangent (√(45/17)) 1 d
  rw [mul_one,one_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 45/17)] at h
  rw [h]
  ring

/-- Choose the first direction coordinate to set the residual value of the polynomial. -/
def direction (k : ℕ) (c d : ℝ) := √((90 + 45*d + c*d^k)/(34 + 45*d))

/-- Positive k makes the first direction coordinate approach the same value for every real c. -/
theorem tangent_limit {k : ℕ} (hk : 0 < k) (c : ℝ) :
    Tendsto (direction k c) (𝓝 0) (𝓝 (√(45/17))) := by
  have h : ContinuousAt (direction k c) 0 := by
    unfold direction
    apply ContinuousAt.sqrt
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have e : direction k c 0 = √(45/17) := by
    unfold direction
    -- This is where the strictly positive exponent makes the perturbation vanish.
    rw [zero_pow hk.ne']
    congr 1
    norm_num
  rw [← e]
  exact h

/-- For nonnegative c and d the selected path gives the prescribed monomial exactly. -/
theorem prescribe (k : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cubic (direction k c d * d) (2*d) d = c*d^(k+2) := by
  have h := tangent (direction k c d) 1 d
  rw [mul_one,one_mul] at h
  -- The numerator is nonnegative and 34 + 45*d is positive for d >= 0.
  -- Thus the quotient is nonnegative and squaring recovers it.
  rw [h, direction, Real.sq_sqrt (by positivity), pow_add]
  have hp : 0 < 34 + 45*d := by positivity
  field_simp <;> ring

/-- At any positive d, the shifted frame on this path is rigid exactly for positive c among
nonnegative c. -/
theorem branch (k : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) :
    SpaceRigid (shift (direction k c d * d) (2*d) d) bars ↔ 0 < c := by
  rw [rigid_iff, prescribe k hc hd.le, mul_ne_zero_iff]
  exact ⟨fun h => lt_of_le_of_ne hc h.1.symm, fun h => ⟨h.ne', pow_ne_zero _ hd.ne'⟩⟩

end Observations.Joint
