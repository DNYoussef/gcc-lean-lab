import GrossmanKatz.Base
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Divergent summation, de Branges spaces and the coefficient inequalities

The Bieberbach argument below operates on arrays of complex coefficients.
The recurrence is coefficient extraction from B' = γ' B. We prove the
Lebedev–Milin exponentiation estimate directly. The Milin hypothesis is
explicit. Nothing here infers it from schlichtness alone.

References for the coefficient argument
* L. de Branges, A proof of the Bieberbach conjecture, Acta Math. 154
  (1985), 137–152, https://doi.org/10.1007/BF02392821.
* J. S. Rosenthal, The Bieberbach Conjecture, pp. 6–9,
  https://probability.ca/jeff/ftpdir/bieb.pdf.

The coefficient argument has two inputs. The recurrence alone gives `lebedev_milin`, matching
the estimate on p. 138 of [DeBranges1985] with the constant coefficient normalized to one. As in
[Rosenthal1989], pp. 6-9, Cauchy-Schwarz controls each increment. A finite difference identity
here collects the exponential factors by induction. The second input is a sign bound. The result
`Flow.bieberbach` derives it from the supplied flow equations, bounds and decay, then uses the
recurrence. The explicit Koebe flow covers order one. The coefficient equalities hold at all
orders. The series product requires absolute convergence at the specified point.

For the Hilbert space example, condition H2 in [DeBranges1963] asks for continuous evaluation at
nonreal points. Here `Space` includes it at every point. The kernel represents that functional
by an inner product as in [Aronszajn1950], Part I, section 2. For affine polynomials this
reduces to a calculation with two coefficients.

The alternating series of ones diverges ordinarily but has Cesaro and Abel value one half under
the definitions in [Hardy1949], section 1.3. For polynomial summands, `polynomial_sum` instead
solves a difference equation. The example in [Candelpergher2017], section 1.2, gives five
twelfths for the positive integers with the normalization interval starting at one. Starting at
zero gives negative one twelfth. The change in value is exactly the integral between the two
origins.

References
[DeBranges1985] L. de Branges, A proof of the Bieberbach conjecture, Acta Mathematica 154, 1985,
doi:10.1007/BF02392821.
[Rosenthal1989] J. S. Rosenthal, The Bieberbach Conjecture, minor thesis, January, 1989.
[DeBranges1963] L. de Branges, Some Applications of Spaces of Entire Functions, Canadian Journal
of Mathematics 15, 1963, doi:10.4153/CJM-1963-058-1.
[Aronszajn1950] N. Aronszajn, Theory of Reproducing Kernels, Transactions of the American
Mathematical Society 68, 1950, doi:10.1090/S0002-9947-1950-0051437-7.
[Hardy1949] G. H. Hardy, Divergent Series, Oxford, Clarendon Press, 1949.
[Candelpergher2017] B. Candelpergher, Ramanujan Summation of Divergent Series, Lecture Notes in
Mathematics 2185, Springer, 2017, doi:10.1007/978-3-319-63630-6.
-/

noncomputable section
open Filter Topology Finset

namespace CrossMath.Bieberbach

/-- β₀ = 1 and B' = γ' B, the coefficient equations for B = exp(γ).
Index zero of γ is unused. -/
def ExpRec (γ β : ℕ → ℂ) : Prop :=
  β 0 = 1 ∧ ∀ k : ℕ, 0 < k →
    (k : ℂ) * β k = ∑ i ∈ range k, ((↑(i + 1) : ℂ) * γ (i + 1)) * β (k - 1 - i)

/-- The usual logarithmic coefficient convention is log(f(z)/z) = 2γ(z).
This is Milin's functional, indexed by i = k - 1. -/
def milin (γ : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((n : ℝ) - i) * (((i : ℝ) + 1) * ‖γ (i+1)‖^2 - 1 / (i + 1 : ℝ))

/-- Sum squared magnitudes after weighting each logarithmic coefficient by its positive index. -/
def energy (γ : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ‖(↑(i+1) : ℂ) * γ (i+1)‖^2

/-- Sum squared magnitudes of the coefficients from zero through n, including the constant term. -/
def mass (β : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ‖β i‖^2

/-- Finite Cauchy–Schwarz with the second sequence reversed. -/
theorem convolution_bound (u v : ℕ → ℂ) (k : ℕ) :
    ‖∑ i ∈ range k, u i * v (k-1-i)‖^2 ≤
      (∑ i ∈ range k, ‖u i‖^2) * ∑ i ∈ range k, ‖v i‖^2 := by
  calc
    -- Take absolute values termwise using the triangle inequality before squaring.
    _ ≤ (∑ i ∈ range k, ‖u i * v (k-1-i)‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ i ∈ range k, ‖u i‖ * ‖v (k-1-i)‖)^2 := by simp only [norm_mul]
    -- Use Cauchy-Schwarz on the nonnegative magnitudes. Reversal merely permutes the second sum.
    _ ≤ (∑ i ∈ range k, ‖u i‖^2) * ∑ i ∈ range k, ‖v (k-1-i)‖^2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [sum_range_reflect (fun i => ‖v i‖^2)]

/-- The recurrence makes the next coefficient a scaled convolution. Cauchy-Schwarz bounds it
using the two partial sums. -/
theorem ExpRec.step {γ β : ℕ → ℂ} (h : ExpRec γ β) (n : ℕ) :
    ((n : ℝ)+1)^2 * ‖β (n+1)‖^2 ≤ energy γ (n+1) * mass β n := by
  have c := convolution_bound (fun i => (↑(i+1) : ℂ) * γ (i+1)) β (n+1)
  rw [← h.2 _ (Nat.succ_pos _), norm_mul, Complex.norm_natCast, Nat.cast_succ, mul_pow] at c
  exact c

/-- The normalized Milin functional telescopes in the energy of γ. -/
theorem milin_step (γ : ℕ → ℂ) (n : ℕ) :
    milin γ (n+1) / ((n : ℝ)+1+1) = milin γ n / ((n : ℝ)+1) +
      (energy γ (n+1) - ((n : ℝ)+1)) / (((n : ℝ)+1)*((n : ℝ)+1+1)) := by
  -- Put both orders on the longer range. The added term has coefficient zero in the shorter
  -- sum.
  have hn : (∑ _i ∈ range (n+1), (1 : ℝ)) = (n : ℝ)+1 := by simp
  have extend : milin γ n =
      ∑ i ∈ range (n+1), ((n : ℝ)-i) * (((i : ℝ)+1)*‖γ (i+1)‖^2 - 1 / (i+1 : ℝ)) := by
    simp [milin, sum_range_succ]
  -- Spread the subtracted index count into one unit per energy term.
  have e : energy γ (n+1) - ((n : ℝ)+1) =
      ∑ i ∈ range (n+1), (‖(↑(i+1) : ℂ) * γ (i+1)‖^2 - 1) := by
    rw [sum_sub_distrib, hn, energy]
  -- The normalized difference now reduces to a single summand identity.
  rw [e, extend, milin, sum_div, sum_div, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [norm_mul, Complex.norm_natCast]
  simp only [Nat.cast_add, Nat.cast_one]
  -- All indices in the denominators have been shifted above zero, so clearing them preserves
  -- equality.
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have hk : 0 < (n : ℝ) + 1 := by positivity
  have hm : 0 < (n : ℝ) + 1 + 1 := by positivity
  field_simp
  ring

/-- Bound one mass increment by the tangent inequality for the exponential, keeping the positive
index factor explicit. -/
private theorem mass_increment {k A B p : ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (h : k^2 * p ≤ A * B) :
    B + p ≤ B * ((k+1)/k) * Real.exp ((A-k)/(k*(k+1))) := by
  -- Divide the increment bound by the positive squared index.
  have hk1 : 0 < k+1 := by positivity
  calc
    B + p ≤ B + A * B / k^2 := by
      apply add_le_add_right
      rw [le_div_iff₀ (by positivity), mul_comm p]
      exact h
    -- Factor out the ratio of consecutive indices. One plus the remaining exponent is at most
    -- its exponential.
    _ = B * ((k+1)/k) * ((A-k)/(k*(k+1)) + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

/-- Second Lebedev–Milin inequality, valid at every order, including zero. -/
theorem lebedev_milin {γ β : ℕ → ℂ} (h : ExpRec γ β) (n : ℕ) :
    mass β n ≤ ((n : ℝ)+1) * Real.exp (milin γ n / ((n : ℝ)+1)) := by
  -- The normalized constant term gives equality at order zero.
  induction n with
  | zero => simp [mass, milin, h.1]
  | succ n ih =>
    -- The old mass is nonnegative. Isolate the last square and split the next exponential into
    -- two factors.
    have hn : 0 < (n : ℝ)+1 := by positivity
    have hb : 0 ≤ mass β n := sum_nonneg fun _ _ => sq_nonneg _
    have add : mass β (n+1) = mass β n + ‖β (n+1)‖^2 := sum_range_succ _ _
    rw [add, Nat.cast_succ, milin_step, Real.exp_add]
    -- Apply the scalar increment bound, then multiply the induction bound by the positive
    -- factors.
    apply (mass_increment hn hb (h.step n)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply (mul_le_mul_of_nonneg_right ih (show 0 ≤ ((n : ℝ)+1+1)/((n : ℝ)+1) by
      positivity)).trans
    -- Cancel the old order factor against the denominator of the ratio.
    exact le_of_eq (by field_simp)

/-- Robertson's bound from a nonpositive Milin functional. -/
theorem robertson_of_milin {γ β : ℕ → ℂ} {n : ℕ} (h : ExpRec γ β)
    (hm : milin γ n ≤ 0) : mass β n ≤ (n : ℝ)+1 := by
  have e := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hm
    (show 0 ≤ (n : ℝ)+1 by positivity))
  exact (lebedev_milin h n).trans (mul_le_of_le_one_right (by positivity) e)

/-- Coefficient a_{n+1} of z B(z)². -/
def coeff (β : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (n+1), β i * β (n-i)

/-- A bound on the squared coefficient sum controls the convolution coefficient by
Cauchy-Schwarz. -/
theorem bieberbach_of_robertson {β : ℕ → ℂ} {n : ℕ} (h : mass β n ≤ (n : ℝ)+1) :
    ‖coeff β n‖ ≤ (n : ℝ)+1 := by
  -- Apply the convolution estimate with the same array on both sides.
  have c : ‖coeff β n‖^2 ≤ mass β n * mass β n := by
    simpa only [coeff, mass, Nat.add_sub_cancel] using convolution_bound β β (n+1)
  -- The mass is nonnegative, so its squared bound also bounds the norm itself.
  refine le_trans ?_ h
  have hp : 0 ≤ mass β n := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- The finite coefficient implication used in the Bieberbach proof. -/
theorem bieberbach_of_milin {γ β : ℕ → ℂ} {n : ℕ} (h : ExpRec γ β)
    (hm : milin γ n ≤ 0) : ‖coeff β n‖ ≤ (n : ℝ)+1 :=
  bieberbach_of_robertson (robertson_of_milin h hm)

/-- At each positive index the logarithmic coefficient is its reciprocal. Index zero drops out. -/
def koebeLog (i : ℕ) : ℂ := (i : ℂ)⁻¹

/-- Each positive index cancels its reciprocal, so the constant sequence of ones solves the
recurrence. -/
theorem koebe_rec : ExpRec koebeLog (fun _ => 1) := by
  refine ⟨rfl, fun k _ => ?_⟩
  -- The shifted indices never vanish. Each of the k terms therefore equals one.
  have e (i : ℕ) : (↑(i+1) : ℂ) * koebeLog (i+1) = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))
  simp only [e, mul_one, sum_const, card_range, nsmul_eq_mul]

/-- Every summand of the Milin functional vanishes for the reciprocal coefficients. -/
theorem koebe_milin (n : ℕ) : milin koebeLog n = 0 := by
  -- The norm of the reciprocal gives the reciprocal real index.
  apply sum_eq_zero
  intro i _
  rw [koebeLog, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  -- The positive index cancels one power in the denominator, leaving exactly the subtracted
  -- term.
  have hi : 0 < (i : ℝ) + 1 := by positivity
  field_simp
  ring

/-- Equality at every index for the coefficients of z/(1-z)². -/
theorem koebe_sharp (n : ℕ) : ‖coeff (fun _ => 1) n‖ = (n : ℝ)+1 := by
  unfold coeff
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul]
  rw [Complex.norm_natCast, Nat.cast_add, Nat.cast_one]

end CrossMath.Bieberbach

namespace CrossMath.Bieberbach

/-!
## The nonnegative derivative in the de Branges argument

Use zero-based weight indices i, so k = i+1. Put qᵢ = -τ'ᵢ/k. In the usual
Loewner chain notation phase i t is κ(t)^k, and u i t is
1/2 + ∑_{j=1}^i j γⱼ(t) κ(t)^(-j). This shifted variable makes the sum
of squares telescope with a zero initial boundary term. We only need each
phase to have modulus one. See Rosenthal, §5, Lemma 5-7.
-/

open scoped RealInnerProductSpace

/-- Sum the logarithmic coefficient defects with the time-dependent weights of the finite flow. -/
def functional (γ : ℕ → ℝ → ℂ) (τ : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, (((i : ℝ)+1) * ‖γ (i+1) t‖^2 - 1 / (i+1 : ℝ)) * τ i t

/-- Finite-order hypotheses for the coefficient flow and the de Branges
weights. Existence of this data for every normalized schlicht map is a
separate analytic problem. -/
structure Flow (n : ℕ) where
  γ : ℕ → ℝ → ℂ
  τ : ℕ → ℝ → ℝ
  q : ℕ → ℝ → ℝ
  u : ℕ → ℝ → ℂ
  phase : ℕ → ℝ → ℂ
  u0 : ∀ t, 0 ≤ t → ‖u 0 t‖ = 1 / 2
  phase_unit : ∀ i < n, ∀ t, 0 ≤ t → ‖phase i t‖ = 1
  split : ∀ i < n, ∀ t, 0 ≤ t →
    ((i : ℝ)+1) • γ (i+1) t = phase i t * (u (i+1) t - u i t)
  drive : ∀ i < n, ∀ t, 0 ≤ t →
    HasDerivAt (γ (i+1)) (phase i t * (u (i+1) t + u i t)) t
  decay : ∀ i < n, ∀ t, 0 ≤ t → HasDerivAt (τ i) (-((i : ℝ)+1) * q i t) t
  nonneg : ∀ i < n, ∀ t, 0 ≤ t → 0 ≤ q i t
  weights : ∀ i < n, ∀ t, 0 ≤ t → τ i t - q i t = τ (i+1) t + q (i+1) t
  terminal : ∀ t, 0 ≤ t → τ n t + q n t = 0
  initial : ∀ i < n, τ i 0 = (n : ℝ) - i
  bounded : ∀ i < n, ∃ K : ℝ, ∀ t, 0 ≤ t → ‖γ (i+1) t‖ ≤ K
  vanishing : ∀ i < n, Tendsto (τ i) atTop (𝓝 0)

/-- Bounded logarithmic coefficients and decaying weights give the terminal
value of the functional. No sign condition on the initial energy is needed. -/
theorem Flow.limit {n : ℕ} (F : Flow n) :
    Tendsto (functional F.γ F.τ n) atTop (𝓝 0) := by
  -- Work at one index first. It has its own bound on the logarithmic coefficient.
  have hi (i : ℕ) (h : i < n) :
      Tendsto (fun t => (((i : ℝ)+1) * ‖F.γ (i+1) t‖^2 - 1 / (i+1 : ℝ)) * F.τ i t)
        atTop (𝓝 0) := by
    obtain ⟨K,hK⟩ := F.bounded i h
    -- Multiply a fixed bound for the coefficient defect by the norm of the vanishing weight.
    let M := ((i : ℝ)+1) * K^2 + 1 / (i+1 : ℝ)
    have v : Tendsto (fun t => M * ‖F.τ i t‖) atTop (𝓝 0) := by
      simpa using (F.vanishing i h).norm.const_mul M
    apply squeeze_zero_norm' _ v
    -- Only nonnegative times matter eventually. Use the triangle inequality to bound the defect.
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((i : ℝ)+1) * ‖F.γ (i+1) t‖^2),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (i+1 : ℝ))]
    unfold M
    -- Squaring preserves the given bound since the coefficient norm is nonnegative.
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hK t ht) 2) (by positivity)) le_rfl
  -- Finite sums preserve the component limits, with no uniform bound across orders needed.
  have hsum : Tendsto (functional F.γ F.τ n) atTop (𝓝 (∑ _i ∈ range n, (0 : ℝ))) := by
    unfold functional
    exact tendsto_finset_sum _ fun i h => hi i (mem_range.mp h)
  simpa using hsum


/-- Multiplying both complex vectors by the same unit preserves their real inner product by the
squared norm identity. -/
private theorem rotate (z a b : ℂ) (hz : ‖z‖ = 1) :
    ⟪z * a, z * b⟫ = ⟪a, b⟫ := by
  have h := norm_add_sq_real (z * a) (z * b)
  rw [← mul_add, norm_mul, norm_mul, norm_mul, hz, one_mul, norm_add_sq_real] at h
  linarith

/-- Package the boundary contribution whose consecutive differences cancel in the flow
derivative. -/
private def flux (a : ℂ) (τ q : ℝ) : ℝ := (2 * ‖a‖^2 - 1/2) * (τ + q)

/-- Local completion of squares before summing by parts. -/
private theorem flow_square {a b z x : ℂ} {k τ q τ' q' : ℝ}
    (hk : 0 < k) (hz : ‖z‖ = 1) (hx : k • x = z * (b - a))
    (ht : τ - q = τ' + q') :
    k * (2 * ⟪x, z * (b + a)⟫) * τ + (k * ‖x‖^2 - 1/k) * (-k * q) =
      ‖b + a‖^2 * q + (flux b τ' q' - flux a τ q) := by
  -- Replace the scaled coefficient by its phased difference. The cross terms cancel by
  -- symmetry.
  have h₁ : k * ⟪x, z * (b + a)⟫ = ‖b‖^2 - ‖a‖^2 := by
    rw [← real_inner_smul_left, hx, rotate _ _ _ hz, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b]
    ring
  -- Unit modulus also turns the scaled squared norm into the squared difference.
  have h₂ : k^2 * ‖x‖^2 = ‖b-a‖^2 := by
    rw [← mul_pow, ← Real.norm_of_nonneg hk.le, ← norm_smul, hx, norm_mul, hz, one_mul]
  -- The index is positive, so its reciprocal cancels in the term from differentiating the
  -- weight.
  have h₃ : (k * ‖x‖^2 - 1/k) * (-k * q) = (1 - ‖b-a‖^2)*q := by
    rw [← h₂]
    field_simp
    ring
  -- Substitute the adjacent-weight relation and expand both squared norms to isolate the flux
  -- difference.
  rw [h₃, mul_left_comm k, h₁, flux, flux, ← ht, norm_sub_sq_real, norm_add_sq_real]
  ring

variable {n : ℕ}

/-- The differential identity of de Branges at every order, for a flow
satisfying the coefficient and weight equations. -/
theorem Flow.sum_of_squares (F : Flow n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (functional F.γ F.τ n)
      (∑ i ∈ range n, ‖F.u (i+1) t + F.u i t‖^2 * F.q i t) t := by
  -- The initial norm one half and the terminal weight equation kill the two boundary terms.
  let T (i : ℕ) := flux (F.u i t) (F.τ i t) (F.q i t)
  have t0 : T 0 = 0 := by norm_num [T, flux, F.u0 t ht]
  have tn : T n = 0 := by simp [T, flux, F.terminal t ht]
  have tel : (∑ i ∈ range n, (T (i+1) - T i)) = 0 := by rw [sum_range_sub, tn, t0, sub_zero]
  -- Add the zero sum of successive flux differences to recover the local derivative formula.
  rw [← add_zero (∑ i ∈ range n, ‖F.u (i+1) t + F.u i t‖^2 * F.q i t), ← tel,
    ← sum_add_distrib]
  -- Differentiate the finite sum one term at a time.
  apply HasDerivAt.fun_sum (A := fun (i : ℕ) x =>
    (((i : ℝ)+1) * ‖F.γ (i+1) x‖^2 - 1 / (i+1 : ℝ)) * F.τ i x)
  intro i hi
  have h := mem_range.mp hi
  -- The product rule uses the two given derivatives. Complete the square using the phase and
  -- weight identities.
  have d := (((F.drive i h t ht).norm_sq.const_mul ((i : ℝ)+1)).sub_const
    (1 / (i+1 : ℝ))).mul (F.decay i h t ht)
  exact d.congr_deriv (flow_square (by positivity) (F.phase_unit i h t ht)
    (F.split i h t ht) (F.weights i h t ht))

/-- Nonnegative weights on the derivative squares make the functional nondecreasing on
nonnegative times. -/
theorem Flow.monotone (F : Flow n) :
    MonotoneOn (functional F.γ F.τ n) (Set.Ici 0) := by
  -- On a convex interval a nonnegative derivative gives monotonicity. The known derivative
  -- supplies continuity too.
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun _ ht => (F.sum_of_squares ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (F.sum_of_squares (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    -- The derivative is a finite sum of squares multiplied by nonnegative factors.
    have ht' : 0 ≤ t := interior_subset ht
    rw [(F.sum_of_squares ht').deriv]
    exact sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (F.nonneg i (mem_range.mp hi) t ht')

/-- The initial weights recover the Milin functional, which cannot exceed the limiting value
zero. -/
theorem Flow.milin_nonpos (F : Flow n) : milin (fun i => F.γ i 0) n ≤ 0 := by
  -- At time zero the weight on each coefficient is precisely its Milin multiplier.
  have init : milin (fun i => F.γ i 0) n = functional F.γ F.τ n 0 := by
    apply sum_congr rfl
    intro i hi
    rw [F.initial i (mem_range.mp hi), mul_comm]
  rw [init]
  -- Monotonicity bounds the initial value by every later one. Pass to the limit at infinity.
  apply ge_of_tendsto F.limit
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact F.monotone (Set.left_mem_Ici) ht ht

/-- The whole implication from Loewner coefficient flow, admissible weights
and decay to the Bieberbach coefficient estimate. -/
theorem Flow.bieberbach (F : Flow n) {β : ℕ → ℂ} (h : ExpRec (fun i => F.γ i 0) β) :
    ‖coeff β n‖ ≤ (n : ℝ)+1 := bieberbach_of_milin h F.milin_nonpos

end CrossMath.Bieberbach

namespace CrossMath.Bieberbach

/-- The Koebe function supplies a concrete equality case on the open unit disk. -/
def koebe (z : ℂ) : ℂ := z / (1-z)^2

/-- Inside the unit disk the power series with coefficient n at degree n sums to the Koebe
function. -/
theorem koebe_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (n : ℂ) * z^n) (koebe z) :=
  hasSum_coe_mul_geometric_of_norm_lt_one hz

/-- Convolving two constant sequences counts the n plus one pairs of indices with sum n. -/
theorem koebe_coeff (n : ℕ) :
    coeff (fun _ => 1) n = (↑(n+1) : ℂ) := by
  simp [coeff]

/-- Two equal Koebe values in the disk force either equal arguments or product one. The latter
is impossible. -/
theorem koebe_injective : Set.InjOn koebe {z : ℂ | ‖z‖ < 1} := by
  intro z hz w hw eq
  have hz' : ‖z‖ < 1 := hz
  have hw' : ‖w‖ < 1 := hw
  -- The product of two points in the disk still has norm less than one.
  have hzw : ‖z*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz'.le).trans_lt hw'
  -- No disk point can equal one, so neither denominator nor the factor one minus the product
  -- vanishes.
  have aux {x : ℂ} (h : ‖x‖ < 1) : 1 - x ≠ 0 := by
    intro h'
    rw [← sub_eq_zero.mp h', norm_one] at h
    exact lt_irrefl _ h
  -- Clear both denominators and factor. The only possible zero factor is the difference of the
  -- inputs.
  have hc := (div_eq_div_iff (pow_ne_zero 2 (aux hz')) (pow_ne_zero 2 (aux hw'))).mp eq
  have h : (z-w)*(1-z*w) = 0 := by linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (aux hzw))

/-- The only possible pole is outside the open disk, so the quotient is complex differentiable
there. -/
theorem koebe_holomorphic : DifferentiableOn ℂ koebe {z : ℂ | ‖z‖ < 1} := by
  intro z hz
  -- The disk condition excludes a zero denominator before applying the quotient rule.
  have h : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz).ne_zero
  apply DifferentiableAt.differentiableWithinAt
  unfold koebe
  apply DifferentiableAt.div
  · exact differentiableAt_id
  · fun_prop
  · exact pow_ne_zero 2 h

/-- Evaluation and the quotient rule give zero value and unit derivative at the origin. -/
theorem koebe_normalized : koebe 0 = 0 ∧ HasDerivAt koebe 1 0 := by
  refine ⟨by simp [koebe], ?_⟩
  -- At zero the denominator is one and the numerator vanishes, leaving the derivative of the
  -- numerator.
  have d := (hasDerivAt_id' (0 : ℂ)).div
    (((hasDerivAt_id' (0 : ℂ)).const_sub (1 : ℂ)).pow 2) (by norm_num)
  simpa [koebe] using d

end CrossMath.Bieberbach

namespace CrossMath.DeBranges

/-!
## Hilbert spaces of entire functions
See L. de Branges, Some Applications of Spaces of Entire Functions,
Canad. J. Math. 15 (1963), https://doi.org/10.4153/CJM-1963-058-1. We use continuous evaluation at every point.
The zero-flip condition is cross-multiplied to handle the removable zero.
-/

open scoped ComplexInnerProductSpace ComplexConjugate

/-- All-point evaluation version of the three de Branges axioms. The
ambient Hilbert space supplies the norm and inner product of each function. -/
structure Space (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  ev : ℂ → H →L[ℂ] ℂ
  faithful : ∀ x y, (∀ z, ev z x = ev z y) → x = y
  entire : ∀ x, Differentiable ℂ (fun z => ev z x)
  flip : ∀ x w, w.im ≠ 0 → ev w x = 0 → ∃ y, ‖y‖ = ‖x‖ ∧
    ∀ z, (z-w) * ev z y = (z-conj w) * ev z x
  reflect : ∀ x, ∃ y, ‖y‖ = ‖x‖ ∧ ∀ z, ev z y = conj (ev (conj z) x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Use the Riesz representation of continuous evaluation at w to obtain a vector in the Hilbert
space. -/
def Space.kernel (D : Space H) (w : ℂ) : H :=
  (InnerProductSpace.toDual ℂ H).symm (D.ev w)

/-- Pairing the kernel vector with a space element returns the value of that element at the
chosen point. -/
theorem Space.reproducing (D : Space H) (w : ℂ) (x : H) :
    ⟪D.kernel w, x⟫ = D.ev w x := InnerProductSpace.toDual_symm_apply

/-- Any vector with this reproduction property is the same vector, by injectivity of the Riesz
map. -/
theorem Space.kernel_unique (D : Space H) (w : ℂ) (y : H)
    (h : ∀ x, ⟪y, x⟫ = D.ev w x) : y = D.kernel w := by
  -- Two representing vectors determine the same continuous functional on every test vector.
  apply (InnerProductSpace.toDual ℂ H).injective
  apply ContinuousLinearMap.ext
  intro x
  rw [InnerProductSpace.toDual_apply, InnerProductSpace.toDual_apply, h, D.reproducing]

/-- Interchanging the kernel arguments conjugates its value by conjugate symmetry of the inner
product. -/
theorem Space.hermitian (D : Space H) (z w : ℂ) :
    conj (D.ev z (D.kernel w)) = D.ev w (D.kernel z) := by
  rw [← D.reproducing, ← D.reproducing, inner_conj_symm]

/-- Cauchy-Schwarz bounds evaluation by the kernel norm times the norm of the element. -/
theorem Space.evaluation_bound (D : Space H) (w : ℂ) (x : H) :
    ‖D.ev w x‖ ≤ ‖D.kernel w‖ * ‖x‖ := by
  rw [← D.reproducing]
  exact norm_inner_le_norm _ _

/-- The affine polynomials with norm squared equal to |a|² + |b|². -/
abbrev Two := EuclideanSpace ℂ (Fin 2)

/-- Evaluate an affine polynomial by a continuous linear combination of the two coordinate
projections. -/
def affineEval (z : ℂ) : Two →L[ℂ] ℂ := EuclideanSpace.proj 0 + z • EuclideanSpace.proj 1

/-- The first coordinate is the constant and the second is the slope in affine evaluation. -/
theorem affineEval_apply (z : ℂ) (x : Two) : affineEval z x = x 0 + z * x 1 := rfl

/-- The norm of a coefficient pair is the square root of the sum of the two squared magnitudes. -/
theorem pair_norm (a b : ℂ) : ‖(!₂[a, b] : Two)‖ = Real.sqrt (‖a‖^2 + ‖b‖^2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rfl

/-- Affine polynomials with their coefficient norm satisfy evaluation, zero reflection and
conjugation requirements. -/
def affine : Space Two where
  ev := affineEval
  faithful := by
    -- Evaluation at zero recovers the constant. Evaluation at one then determines the slope.
    intro x y h
    simp only [affineEval_apply] at h
    have h₀ : x 0 = y 0 := by simpa using h 0
    have h₁ : x 1 = y 1 := by simpa [h₀] using h 1
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)
  entire := by
    intro x
    -- An affine expression in the evaluation point is entire.
    simp only [affineEval_apply]
    fun_prop
  flip := by
    intro x w _ hw
    -- A zero at w determines the constant coefficient. Replace w by its conjugate in this
    -- relation.
    rw [affineEval_apply] at hw
    have e : x 0 = -(w * x 1) := eq_neg_of_add_eq_zero_left hw
    refine ⟨!₂[-(conj w * x 1), x 1], ?_, ?_⟩
    -- Conjugation preserves the magnitude, so changing this coefficient preserves the norm.
    · rw [pair_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, e]
      simp only [norm_neg, norm_mul, Complex.norm_conj]
    -- Cross multiplication verifies the reflection identity even when z equals the zero.
    · intro z
      change (z-w) * (-(conj w * x 1) + z * x 1) = (z-conj w) * (x 0 + z * x 1)
      rw [e]
      ring
  reflect := by
    intro x
    -- Reflect the entire function by conjugating both coefficients without changing their
    -- magnitudes.
    refine ⟨!₂[conj (x 0), conj (x 1)], ?_, ?_⟩
    · rw [pair_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Complex.norm_conj]
    · intro z
      change conj (x 0) + z * conj (x 1) = conj (x 0 + conj z * x 1)
      simp

/-- The kernel vector has constant coefficient one and slope equal to the conjugate of the
evaluation point. -/
theorem affine_kernel (w : ℂ) : affine.kernel w = !₂[(1 : ℂ), conj w] := by
  symm
  -- It suffices to test the proposed vector against arbitrary coefficient pairs.
  apply affine.kernel_unique
  intro x
  -- The inner product conjugates its first argument, restoring w in the slope term.
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change ⟪(1 : ℂ), x 0⟫ + ⟪conj w, x 1⟫ = x 0 + w * x 1
  simp [mul_comm]

/-- Evaluating the kernel vector at z gives one plus z times the conjugate of w. -/
theorem affine_kernel_eval (w z : ℂ) :
    affine.ev z (affine.kernel w) = 1 + z * conj w := by
  rw [affine_kernel]
  rfl

end CrossMath.DeBranges

namespace CrossMath.Divergence

/-!
## Ordinary convergence, Cesàro and Abel values

The series start at n = 0 in this section. Partial sums take exactly n terms.
See G. H. Hardy, Divergent Series (1949), ch. I.
-/

/-- Sum exactly n terms starting at index zero. The empty sum is zero. -/
def partialSum (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, a i

/-- A Cesaro value is the limit of the averages of the first n nonempty partial sums. -/
def Cesaro (a : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ range n, partialSum a (i+1)) / n) atTop (𝓝 s)

/-- An Abel value is the left limit at one of the power series summed for every real radius from
zero up to one. -/
def Abel (a : ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ r : ℝ, 0 ≤ r → r < 1 → HasSum (fun i => a i * r^i) (F r)) ∧
    Tendsto F (𝓝[<] 1) (𝓝 s)

/-- Consecutive partial sums have the same limit under ordinary convergence, so their
differences tend to zero. -/
theorem ordinary_terms {a : ℕ → ℝ} {s : ℝ} (h : Tendsto (partialSum a) atTop (𝓝 s)) :
    Tendsto a atTop (𝓝 0) := by
  have h' := ((tendsto_add_atTop_iff_nat 1).mpr h).sub h
  simpa only [partialSum, sum_range_succ, add_sub_cancel_left, sub_self] using h'

/-- Alternate positive and negative units, starting with a positive unit. -/
def grandi (n : ℕ) : ℝ := (-1)^n

/-- These terms have constant magnitude one, contradicting the necessary condition for ordinary
convergence. -/
theorem grandi_diverges (s : ℝ) : ¬Tendsto (partialSum grandi) atTop (𝓝 s) := by
  intro h
  -- Taking norms in the necessary term limit would force a constant sequence of ones to tend
  -- to zero.
  have e : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa [grandi, norm_pow] using (ordinary_terms h).norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds e)

/-- Every positive integer is at least one, so the partial sums cannot converge to a finite real
number. -/
theorem positives_diverge (s : ℝ) :
    ¬Tendsto (partialSum (fun n => (n : ℝ)+1)) atTop (𝓝 s) := by
  intro h
  -- Passing the uniform lower bound of one to a hypothetical zero limit is impossible.
  have e : (1 : ℝ) ≤ 0 := ge_of_tendsto (ordinary_terms h)
    (Eventually.of_forall fun n => le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1)) e

/-- The geometric series with ratio minus the radius gives Abel value one half at the limiting
radius. -/
theorem grandi_abel : Abel grandi (1/2) := by
  refine ⟨fun r => (1 - -r)⁻¹, ?_, ?_⟩
  -- For radii below one and at least zero the geometric ratio has magnitude below one.
  · intro r hr hr'
    have h : ‖-r‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg hr]; exact hr'
    simpa only [grandi, neg_eq_neg_one_mul r, mul_pow] using
      hasSum_geometric_of_norm_lt_one h
  -- The denominator tends to two and stays nonzero near one, giving the required left limit.
  · have h : ContinuousAt (fun r : ℝ => (1 - -r)⁻¹) 1 := by
      apply ContinuousAt.inv₀
      · fun_prop
      · norm_num
    apply tendsto_nhdsWithin_of_tendsto_nhds
    convert h.tendsto using 2
    norm_num

/-- The finite geometric sum describes the alternating partial sums at every length, including
zero. -/
theorem grandi_partial (n : ℕ) : partialSum grandi n = (1 - (-1)^n) / 2 := by
  unfold partialSum grandi
  rw [geom_sum_eq (by norm_num : (-1 : ℝ) ≠ 1)]
  ring

/-- A bounded correction divided by the number of partial sums vanishes, leaving Cesaro value
one half. -/
theorem grandi_cesaro : Cesaro grandi (1/2) := by
  -- Add one partial sum at a time to separate the linear trend from the last alternating
  -- correction.
  have h (n : ℕ) : (∑ i ∈ range n, partialSum grandi (i+1)) =
      (n : ℝ)/2 + partialSum grandi n / 2 := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih => rw [sum_range_succ, ih, grandi_partial, grandi_partial,
        Nat.cast_succ, pow_succ]; ring
  -- The triangle inequality bounds that last partial sum in magnitude by one at every index.
  have hn (n : ℕ) : ‖partialSum grandi n‖ ≤ 1 := by
    rw [grandi_partial, norm_div]
    have hb := norm_sub_le (1 : ℝ) ((-1)^n)
    rw [norm_pow] at hb
    norm_num at hb ⊢
    linarith
  -- After division by n its magnitude is squeezed between zero and the reciprocal of n.
  have t : Tendsto (fun n : ℕ => partialSum grandi n / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (hn n) (Nat.cast_nonneg _)
  -- Add one half to half the vanishing correction and identify this expression with the
  -- average.
  have g := (t.div_const 2).const_add (1/2)
  rw [zero_div, add_zero] at g
  apply g.congr'
  -- Eventually n is positive, so division by n cancels the linear trend exactly.
  filter_upwards [eventually_gt_atTop 0] with n hn'
  rw [h]
  have : (n : ℝ) ≠ 0 := by positivity
  rw [add_div, div_right_comm (n : ℝ) 2 (n : ℝ), div_self this,
    div_right_comm (partialSum grandi n)]

/-!
## Ramanujan summation of polynomial inputs

Here the series starts at 1. For R(x)-R(x+1)=f(x), the value is R(1),
normalized by zero integral on the unit interval starting at a. The polynomial
restriction excludes nonconstant periodic differences. The integral fixes the
remaining constant. The convention of Candelpergher, Ramanujan Summation of Divergent
Series (2017), https://doi.org/10.1007/978-3-319-63630-6, uses a = 1.
-/

open Polynomial
open MeasureTheory

/-- A polynomial is continuous because sums and monomials are continuous. -/
private theorem poly_continuous (P : ℝ[X]) : Continuous (fun x => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a => simp only [eval_monomial]; fun_prop

/-- Find a polynomial whose value minus its value one unit later gives the summand, fix zero
mean on the chosen unit interval and evaluate at one. -/
def Ramanujan (a : ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ P : ℝ[X], (∀ x, P.eval x - P.eval (x+1) = f x) ∧
    (∫ x in a..a+1, P.eval x) = 0 ∧ P.eval 1 = s

/-- Two polynomial solutions have constant difference because they agree up to that constant at
every natural number. -/
theorem difference_constant {P Q : ℝ[X]}
    (h : ∀ x : ℝ, P.eval x - P.eval (x+1) = Q.eval x - Q.eval (x+1))
    (x : ℝ) : P.eval x - Q.eval x = P.eval 1 - Q.eval 1 := by
  -- To show a polynomial is constant it suffices to match that constant at infinitely many
  -- inputs.
  have e : P - Q = C (P.eval 0 - Q.eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨n, rfl⟩
    change (P - Q).eval (n : ℝ) = (C (P.eval 0 - Q.eval 0)).eval (n : ℝ)
    rw [eval_sub, eval_C]
    -- The difference equation propagates the value at zero through every natural successor.
    induction n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ]
      linarith [h n]
  -- Evaluate the resulting polynomial identity at x and one.
  rw [← eval_sub, ← eval_sub, e, eval_C, eval_C]

/-- Dependence on the lower endpoint is itself an ordinary integral. -/
theorem Ramanujan.change_origin {a b s t : ℝ} {f : ℝ → ℝ}
    (hs : Ramanujan a f s) (ht : Ramanujan b f t) :
    t - s = ∫ x in a..b, f x := by
  -- Extract the two polynomial witnesses. Continuity supplies integrability on every required
  -- interval.
  obtain ⟨P,hP,p,rfl⟩ := hs
  obtain ⟨Q,hQ,q,rfl⟩ := ht
  have hp (u v : ℝ) : IntervalIntegrable (fun x => P.eval x) volume u v :=
    (poly_continuous P).intervalIntegrable _ _
  have hq (u v : ℝ) : IntervalIntegrable (fun x => Q.eval x) volume u v :=
    (poly_continuous Q).intervalIntegrable _ _
  -- Their difference is constant, so its integral over a unit interval equals its value at
  -- one.
  have diff := difference_constant (P := Q) (Q := P) fun x => (hQ x).trans (hP x).symm
  have h₁ : (∫ x in b..b+1, Q.eval x - P.eval x) = Q.eval 1 - P.eval 1 := by
    have const : (fun x => Q.eval x - P.eval x) = fun _ : ℝ => Q.eval 1 - P.eval 1 := funext diff
    rw [const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  -- Use the second normalization to replace that integral by the negative integral of the
  -- first witness.
  rw [intervalIntegral.integral_sub (hq _ _) (hp _ _), q] at h₁
  have h₂ : (∫ x in a..b, f x) = (∫ x in a..a+1, P.eval x) - ∫ x in b..b+1, P.eval x := by
    -- Substitute the unit difference of the first witness for the integrand.
    have e : f = fun x => P.eval x - P.eval (x+1) := (funext hP).symm
    have hg : Continuous (fun x : ℝ => P.eval (x+1)) :=
      (poly_continuous P).comp (continuous_id.add (continuous_const (y := (1 : ℝ))))
    rw [e]
    change (∫ x in a..b, P.eval x - P.eval (x+1)) = _
    -- Translating by one cancels the common interval contribution and leaves two unit intervals.
    rw [intervalIntegral.integral_sub (hp _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right (fun x => P.eval x) 1,
      intervalIntegral.integral_interval_sub_interval_comm (hp _ _) (hp _ _) (hp _ _)]
  -- The first normalization removes the initial interval. The remaining term is the difference
  -- of values.
  rw [h₂, p, h₁]

/-- At a fixed origin the integral measuring a change of normalization is zero, forcing the
values to agree. -/
theorem Ramanujan.unique {a s t : ℝ} {f : ℝ → ℝ} (hs : Ramanujan a f s)
    (ht : Ramanujan a f t) : s = t := by
  have g := ht.change_origin hs
  rw [intervalIntegral.integral_same] at g
  exact sub_eq_zero.mp g

/-- A single formula covers every affine summand and every real origin. -/
theorem ramanujan_affine (a b c : ℝ) :
    Ramanujan a (fun x => b*x + c) (b * (a^2/2 - 1/12) + c * (a-1/2)) := by
  -- Choose a quadratic whose difference gives the desired affine function. Its constant fixes
  -- the normalization.
  let d := b * (a^2/2 - 1/12) + c * (a+1/2)
  let P : ℝ[X] := C (-b/2)*X^2 + C (b/2-c)*X + C d
  have evalP : (fun x => P.eval x) = fun x => (-b/2)*x^2 + (b/2-c)*x + d := by
    funext x
    simp [P]
  refine ⟨P, ?_, ?_, ?_⟩
  -- Expanding the unit difference cancels the quadratic term and removes the arbitrary
  -- constant.
  · intro x
    simp [P]
    ring
  -- Integrate the quadratic, linear and constant terms separately over the chosen unit
  -- interval.
  · rw [evalP]
    have h₁ : Continuous (fun x : ℝ => (-b/2)*x^2) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => (b/2-c)*x) := by fun_prop
    rw [intervalIntegral.integral_add ((h₁.fun_add h₂).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    -- The selected constant cancels the integrated nonconstant terms.
    unfold d
    norm_num
    ring
  -- Evaluation at one now gives the claimed value for this origin.
  · simp [P,d]
    ring

/-- With the unit interval starting at one, the affine formula assigns five twelfths to the
positive integers. -/
theorem positives_origin_one : Ramanujan 1 id (5/12) := by
  convert ramanujan_affine 1 1 0 using 1
  · funext x; simp
  · norm_num

/-- With the unit interval starting at zero, the same affine formula assigns negative one
twelfth. -/
theorem positives_origin_zero : Ramanujan 0 id (-1/12) := by
  convert ramanujan_affine 0 1 0 using 1
  · funext x; simp
  · norm_num

/-- Uniqueness at origin one rules out the value obtained at origin zero. -/
theorem positives_origin_one_excludes_negative : ¬Ramanujan 1 id (-1/12) := by
  intro h
  have := positives_origin_one.unique h
  norm_num at this

end CrossMath.Divergence

namespace CrossMath.Divergence

open Polynomial

/-- Triangular inversion of finite differences using the binomial theorem. -/
private theorem power_primitive (n : ℕ) :
    ∃ P : ℝ[X], ∀ x : ℝ, P.eval x - P.eval (x+1) = x^n := by
  -- Strong induction provides solutions for every power strictly below the target degree.
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aux (i : ℕ) : ∃ P : ℝ[X], i < n →
        ∀ x : ℝ, P.eval x - P.eval (x+1) = x^i := by
      by_cases hi : i < n
      · obtain ⟨P,hP⟩ := ih i hi
        exact ⟨P, fun _ => hP⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    -- Combine the lower-degree primitives with the binomial coefficients of the next power.
    choose P hP using aux
    let R := ∑ i ∈ range n, P i * C (↑((n+1).choose i) : ℝ)
    refine ⟨C (-1/((n : ℝ)+1)) * (X^(n+1) + R), fun x => ?_⟩
    -- Taking a difference term by term recovers precisely the lower terms in the binomial
    -- expansion.
    have d : R.eval x - R.eval (x+1) = ∑ i ∈ range n, x^i * (↑((n+1).choose i) : ℝ) := by
      unfold R
      rw [eval_finset_sum, eval_finset_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      rw [eval_mul, eval_mul, eval_C, eval_C, ← sub_mul, hP i (mem_range.mp hi)]
    -- Separate the top two powers. The highest cancels and the next has coefficient n plus one.
    have b := add_pow x 1 (n+1)
    rw [sum_range_succ, sum_range_succ] at b
    simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_succ_self_right,
      Nat.cast_add, Nat.cast_one] at b
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
    -- The lower terms cancel against the correction. Divide by the negative of the positive
    -- leading factor.
    rw [b, ← d]
    have hn : 0 < (n : ℝ)+1 := by positivity
    field_simp
    ring

/-- Build a polynomial with the requested unit difference by adding and scaling solutions for
powers. -/
theorem polynomial_primitive (Q : ℝ[X]) :
    ∃ P : ℝ[X], ∀ x : ℝ, P.eval x - P.eval (x+1) = Q.eval x := by
  induction Q using Polynomial.induction_on' with
  -- Adding two primitives adds their differences.
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    refine ⟨P+Q, fun x => ?_⟩
    simp only [eval_add]
    linarith [hP x, hQ x]
  | monomial n a =>
    -- A scalar multiple of a power needs just the same multiple of its primitive.
    obtain ⟨P,hP⟩ := power_primitive n
    refine ⟨C a * P, fun x => ?_⟩
    rw [eval_mul, eval_mul, eval_C, eval_C, ← mul_sub, hP, eval_monomial]

/-- Existence and uniqueness for every polynomial, at every normalization. -/
theorem polynomial_sum (a : ℝ) (Q : ℝ[X]) :
    ∃! s, Ramanujan a (fun x => Q.eval x) s := by
  -- Subtract the integral over the normalization interval, whose length is one.
  obtain ⟨P,hP⟩ := polynomial_primitive Q
  let c := ∫ x in a..a+1, P.eval x
  have hs : Ramanujan a (fun x => Q.eval x) ((P-C c).eval 1) := by
    refine ⟨P - C c, fun x => ?_, ?_, rfl⟩
    -- The subtracted constant cancels from the difference and sets the interval integral to
    -- zero.
    · simp only [eval_sub, eval_C]
      linarith [hP x]
    · simp only [eval_sub, eval_C]
      rw [intervalIntegral.integral_sub ((poly_continuous P).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
      change c - _ = 0
      ring
  -- Uniqueness follows from the change of origin formula with equal endpoints.
  exact ⟨_, hs, fun _ h => h.unique hs⟩

end CrossMath.Divergence

namespace CrossMath.Bieberbach

/-- At a point of absolute convergence the Cauchy product, times z, sums to z times B squared. -/
theorem coeff_series {β : ℕ → ℂ} {z B : ℂ}
    (h : HasSum (fun i => β i * z^i) B) (ha : Summable (fun i => ‖β i * z^i‖)) :
    HasSum (fun n => coeff β n * z^(n+1)) (z * B^2) := by
  -- Absolute convergence permits the Cauchy product of the series with itself at the given
  -- point.
  have c := (hasSum_sum_range_mul_of_summable_norm ha ha).mul_right z
  rw [h.tsum_eq] at c
  convert c using 1
  · funext n
    -- Group terms by total degree. In each pair the indices sum to n because the first index is
    -- at most n.
    rw [coeff, sum_mul, sum_mul]
    apply sum_congr rfl
    intro i hi
    have p : z^i * z^(n-i) = z^n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    -- The additional factor z shifts every resulting degree up by one.
    rw [pow_succ, ← p]
    ring
  · ring

end CrossMath.Bieberbach

namespace CrossMath.Divergence

/-- An ordinary limit of partial sums is preserved by taking their arithmetic means. -/
theorem Cesaro.regular {a : ℕ → ℝ} {s : ℝ} (h : Tendsto (partialSum a) atTop (𝓝 s)) :
    Cesaro a s := by
  simpa only [Cesaro, div_eq_inv_mul] using ((tendsto_add_atTop_iff_nat 1).mpr h).cesaro

/-- A single sequence of averages can have only one finite real limit. -/
theorem Cesaro.unique {a : ℕ → ℝ} {s t : ℝ} (hs : Cesaro a s) (ht : Cesaro a t) :
    s = t := tendsto_nhds_unique hs ht

/-- Two Abel witnesses agree near one by uniqueness of each power series sum, hence have the
same left limit. -/
theorem Abel.unique {a : ℕ → ℝ} {s t : ℝ} (hs : Abel a s) (ht : Abel a t) : s = t := by
  -- Compare the two power series witnesses on radii just below one.
  obtain ⟨f, hf, hs⟩ := hs
  obtain ⟨g, hg, ht⟩ := ht
  refine tendsto_nhds_unique (hs.congr' ?_) ht
  -- Eventually these radii are positive. Uniqueness of the sum makes both witnesses coincide
  -- there.
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hpos
  exact (hf r (le_of_lt hpos) hr).unique (hg r (le_of_lt hpos) hr)

end CrossMath.Divergence

namespace CrossMath.Bieberbach

/-- Order one of the Koebe chain realizes the hypotheses with q = τ = e⁻ᵗ.
Only the k = 1 coefficient participates at this order. -/
def koebeOneFlow : Flow 1 where
  γ i _ := koebeLog i
  τ i t := if i = 0 then Real.exp (-t) else 0
  q i t := if i = 0 then Real.exp (-t) else 0
  u i _ := if i = 0 then 1/2 else -1/2
  phase _ _ := -1
  u0 := by intro t _; norm_num [norm_div]
  phase_unit := by intro i _ t _; norm_num
  split := by
    -- At order one only index zero occurs. The negative phase changes the difference of halves
    -- into one.
    intro i hi t _
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    norm_num [koebeLog]
  drive := by
    -- The coefficient is constant and the two neighboring shifted values add to zero.
    intro i hi t _
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    convert hasDerivAt_const t (koebeLog (0+1)) using 1
    norm_num
  decay := by
    -- The nonzero weight is the decaying exponential, whose derivative is its negative.
    intro i hi t _
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simpa using (hasDerivAt_id' t).neg.exp
  nonneg := by
    -- The active rate is positive and the unused rates are zero.
    intro i _ t _
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  weights := by intro i _ t _; simp
  terminal := by intro t _; simp
  initial := by
    -- The active weight starts at one, the only required initial coefficient.
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simp
  bounded := by intro i _; exact ⟨‖koebeLog (i+1)‖, fun _ _ => le_rfl⟩
  vanishing := by
    -- Exponential decay gives the final limit at the single active index.
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero

/-- The explicit order-one flow and the constant coefficient array give the bound two for the
second coefficient. -/
theorem koebe_flow_order_one : ‖coeff (fun _ => 1) 1‖ ≤ (1 : ℝ) + 1 := by
  simpa using koebeOneFlow.bieberbach (β := fun _ => 1) koebe_rec

end CrossMath.Bieberbach
