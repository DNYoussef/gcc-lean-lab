import CrossMath.Cluster

/-!
# From the shell law to the cluster law

Write y = F+1/2. For an odd function with central difference A times the square
of the input plus a constant, the value at one half is half that constant.

After a half-step change of coordinate, an odd polynomial of degree at most three sums the
even shell law. For a nonzero quadratic coefficient this polynomial is cubic. The contribution
proportional to A in `primitive` is a multiple of the third Bernoulli polynomial evaluated half
a step to the right. Compare the difference, reflection and
power-sum identities in [Dilcher2026] and their rational counterparts in
[NarayananLoeffler2021]. The value in `forced_center` follows for any odd solution, while
`unique_cubic` determines just the two displayed coefficients.

For the face-centered cubic lattice, Theorem 2.5 and the example on page 2374 of
[ConwaySloane1997] give the reflection and shell identities. Compare the centered counts in
[TeoSloane1985]. The reflection for reflexive lattice polytopes in [BeyEtAl2006] gives geometric
context. Here `actual` uses the previously proved integer count.

Shifting the origin changes elasticity. In `centered` and `unshifted`, the ordinary derivative
at corresponding inputs agrees but the factor multiplying it in the elasticity formula
[KaymakYalcin2023] changes. The limit for `exponentAt` concerns the chosen centered cubic.

References
[ConwaySloane1997] J. H. Conway and N. J. A. Sloane, Low-dimensional lattices. VII. Coordination
sequences, Proc. R. Soc. Lond. A 453, 1997, doi:10.1098/rspa.1997.0126.
[Dilcher2026] K. Dilcher, Bernoulli and Euler Polynomials, NIST Digital Library of Mathematical
Functions, Chapter 24, version 1.2.9, 2026.
[NarayananLoeffler2021] A. Narayanan and D. Loeffler, Mathlib.NumberTheory.BernoulliPolynomials,
Mathlib4, file copyright year, 2021.
[BeyEtAl2006] C. Bey, M. Henk and J. M. Wills, Notes on the Roots of Ehrhart Polynomials,
preprint v1, 2006, arXiv:math/0606089.
[KaymakYalcin2023] S. Kaymak and N. Yalcin, On Bigeometric Laplace Integral Transform, Journal
of the Institute of Science and Technology 13(3), 2023, doi:10.21597/jist.1283580.
[TeoSloane1985] B. K. Teo and N. J. A. Sloane, Magic Numbers in Polygonal and Polyhedral
Clusters, Inorganic Chemistry 24, 4545-4558, 1985, doi:10.1021/ic00220a025.
-/
noncomputable section
namespace CrossMath.Centering
open GK Synergetics Filter Topology

/-- An odd polynomial of degree at most three with the prescribed central difference. -/
def primitive (A χ y : ℝ) := (A/3)*y^3 + (χ-A/12)*y

/-- Evaluating half a step above and below the input recovers the shell quadratic by
subtraction. -/
theorem central (A χ x : ℝ) :
    primitive A χ (x+1/2) - primitive A χ (x-1/2) = A*x^2 + χ := by
  unfold primitive
  ring

/-- Changing the sign of the centered coordinate reverses the primitive's sign. -/
theorem odd (A χ : ℝ) : ∀ x : ℝ, primitive A χ (-x) = -primitive A χ x := by
  intro x; unfold primitive; ring

/-- Oddness and the difference identity at zero alone determine the value at one half. -/
theorem forced_center {g : ℝ → ℝ} (hg : ∀ x : ℝ, g (-x) = -g x) {A χ : ℝ}
    (hd : ∀ x, g (x+1/2) - g (x-1/2) = A*x^2 + χ) :
    g (1/2) = χ/2 := by
  -- At zero the central difference compares opposite inputs, so its value is twice the
  -- positive-side evaluation.
  have e := hd 0
  rw [zero_add, zero_sub, hg] at e
  linarith

/-- An odd polynomial of degree at most three with the required difference has these two
coefficients. -/
theorem unique_cubic {A χ u v : ℝ}
    (h : ∀ x : ℝ, (u*(x+1/2)^3+v*(x+1/2)) -
        (u*(x-1/2)^3+v*(x-1/2)) = A*x^2+χ) :
    u = A/3 ∧ v = χ-A/12 := by
  -- The two samples at zero and one already give independent equations for the coefficients.
  constructor <;> linarith [h 0,h 1]

/-- Starting with half the constant, sum the shell values at the integers from one through n. -/
theorem recover (A χ : ℝ) (n : ℕ) :
    primitive A χ ((n:ℝ)+1/2) =
      χ/2 + ∑ i ∈ Finset.range n, (A*((i:ℝ)+1)^2+χ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, Finset.sum_range_zero, add_zero]
    exact forced_center (odd A χ) (central A χ)
  | succ n ih =>
    -- Advance the center by one step. The difference adds precisely the next integer shell.
    have e := central A χ ((n:ℝ)+1)
    rw [show (n:ℝ)+1-1/2 = n+1/2 by ring, ih] at e
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- The real interpolant for the FCC cumulative count, shifted so scale zero represents one
central site. -/
def cluster (x : ℝ) := primitive 10 2 (x+1/2)
/-- The rational expression for the centered elasticity on positive inputs. -/
def exponentAt (x : ℝ) := (60*x^2+7)/(20*x^2+7)

/-- Each nonnegative integer sample of the interpolant counts all FCC sites in the corresponding
dilation. -/
theorem actual (n : ℕ) : cluster n = ((Cluster.sites n).ncard : ℝ) := by
  have h : 3 * ((Cluster.sites n).ncard:ℝ) = 10*(n:ℝ)^3 + 15*(n:ℝ)^2 + 11*n + 3 := by
    exact_mod_cast Cluster.lattice_polynomial n
  unfold cluster primitive
  linarith

/-- The backward difference equals the shell polynomial at every real input. At zero this
difference is two even though the center has one site. -/
theorem shell_increment (x : ℝ) :
    cluster x - cluster (x-1) = (Frequency.shell x).val := by
  rw [cluster, cluster, show x-1+1/2=x-1/2 by ring, central]
  rfl

/-- Both factors of the centered FCC polynomial are positive on the positive half-line. -/
theorem centered_pos {y : ℝ} (hy : 0 < y) : 0 < primitive 10 2 y := by
  rw [show primitive 10 2 y = y*(20*y^2+7)/6 by unfold primitive; ring]
  positivity

/-- The ordinary derivative of the centered FCC polynomial is a positive quadratic. -/
theorem derivative (y : ℝ) :
    HasDerivAt (primitive 10 2) ((60*y^2+7)/6) y := by
  convert (((hasDerivAt_id' y).pow 3).const_mul (10/3)).add
    ((hasDerivAt_id' y).const_mul (2-10/12)) using 1
  norm_num
  ring

/-- At a positive centered input the log of the bigeometric derivative equals the stated
rational exponent. -/
theorem centered (a : Pos) :
    Real.log (D geometric geometric (onPos (Euler.positive (primitive 10 2))) a).val =
      exponentAt a.val := by
  -- Positivity justifies using the local derivative rule at this input before clearing
  -- denominators.
  rw [(Euler.local_hasD (a := a) (derivative a.val) (centered_pos a.property)).D_eq,
    geometric_apply, Real.log_exp, exponentAt]
  have hp := centered_pos a.property
  rw [div_eq_div_iff hp.ne' (by positivity)]
  unfold primitive
  ring

/-- The same count in an unshifted frequency coordinate has a different elasticity. -/
theorem unshifted (a : Pos) :
    Real.log (D geometric geometric (onPos (Euler.positive cluster)) a).val =
      a.val/(a.val+1/2) * exponentAt (a.val+1/2) := by
  -- The translation has derivative one, so only the input factor in the logarithmic slope
  -- changes.
  have hd := (derivative (a.val+1/2)).comp a.val ((hasDerivAt_id' a.val).add_const (1/2))
  have h : 0 < a.val + 1/2 := add_pos a.property (by norm_num)
  have hp := centered_pos h
  have hc : HasDerivAt cluster ((60*(a.val+1/2)^2+7)/6) a.val := by
    simpa only [mul_one] using hd
  rw [(Euler.local_hasD (a := a) hc hp).D_eq, geometric_apply, Real.log_exp, exponentAt,
    div_mul_div_comm, cluster, div_eq_div_iff hp.ne' (mul_pos h (by positivity)).ne']
  unfold primitive
  ring

/-- The difference between three and the centered exponent is fourteen divided by a positive
quadratic. -/
theorem gap (x : ℝ) : 3 - exponentAt x = 14/(20*x^2+7) := by
  unfold exponentAt
  field_simp
  ring

/-- The centered exponent approaches three as the real centered input grows without bound. -/
theorem limit : Tendsto exponentAt atTop (𝓝 3) := by
  have g : Tendsto (fun x : ℝ => 20*x^2+7) atTop atTop := by
    refine tendsto_atTop_mono (f := fun x : ℝ => 20*x^2)
      (fun x => by dsimp; linarith) ?_
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num)
  -- The denominator diverges, forcing the explicit gap to tend to zero.
  have t := (tendsto_const_nhds (x := (3:ℝ))).sub (g.const_div_atTop 14)
  rw [sub_zero] at t
  exact t.congr fun x => by linarith [gap x]

end CrossMath.Centering
