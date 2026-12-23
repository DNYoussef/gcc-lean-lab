import GrossmanKatz.Fitting
import GKRelatives.Grids

/-!
# Deciding against positive mixtures from a finite experiment

A finite list of weights with nonnegative generating polynomial is a dual
certificate for any positive mixture of geometric sequences. This includes
power laws on a geometric grid and exponential responses on a uniform grid.
The error radii may depend on the sample. An exact five-point example has
strictly increasing log secants yet requires at least 10% relative error.

Terms. A positive mixture of geometric sequences is y k = sum_i a_i * r_i^k with a_i >= 0 and r_i >
0 (`Model`). The content is the easy half of the classical duality with moment sequences: if the
polynomial b(z) = sum_k b_k z^k is >= 0 for every z > 0, then sum_k b_k y_k = sum_i a_i b(r_i) >= 0
for every positive mixture (`positive`; `integral_positive` is the version for a continuous
spectrum). In words: a polynomial that is nonnegative on the positive bases gives an inequality that
every positive mixture must satisfy, and a sample that violates it rules such a mixture out.
A negative weighted data sum rules out an exact fit. With error radii err_k, the same test rules out
a fit if sum_k b_k data_k + sum_k |b_k| err_k is still negative (`robust`, `necessary`).

The example. Take the five values 41, 55/9, 1, 55/81, 41/81 at k = 0..4 and the weights of the
square ((z-1)(9z-1))^2, namely 1, -20, 118, -180, 81 (`witness`). The weighted sum of the data is
-400/9, while the weights have absolute sum 4000/9 against the data, so a mixture within relative
error eps needs eps >= 1/10 (`necessary`). The two-term sequence `boundary` (bases 1/9 and 1) is a
positive mixture by `boundary_model`; the reverse implication of `threshold` checks that it fits
within 10%, so 1/10 is the exact threshold (`threshold`). The data decrease and are strictly log-
convex, so they pass those two local tests (`passes_local`). `autocorrelation` shows that the same
weighted sum is nonnegative for any real bilinear form B with B(v,v) >= 0 and vectors x i with
B(x(i+1), x j) = B(x i, x(j+1)), for instance the autocorrelation of a self-adjoint evolution,
without the spectral theorem.

Comparison with the literature. The duality used is the easy direction of Haviland's theorem (a
moment functional is nonnegative on every polynomial that is nonnegative on the support; the
converse is the hard direction and is not used; [Schmudgen2020], Theorem 1.2 in Chapter 1). Positive
semidefiniteness of the Hankel matrices of a Stieltjes moment sequence is part of [Schmudgen2020],
Theorem 3.2: a real sequence is a moment sequence of a measure on [0, infinity) iff its Hankel
matrices, and those of its shift, are positive semidefinite. We evaluate one Hankel quadratic form
at the coefficient vector (1, -10, 9) of p(z) = (z-1)(9z-1); the witness weights are the
coefficients of p(z)^2. That theorem is stated for an infinite sequence and measures on [0,
infinity), which contain our finite mixtures of bases r > 0; we use only the necessary direction, on
finitely many indices. The statements of Theorems 1.2 and 3.2 do not give this
relative-error test, the five-point
example, or the shift-symmetric bilinear-form result in `autocorrelation`. The five-point example
uses one ordinary Hankel quadratic form; the general finite-data test (`robust`) accepts any
polynomial nonnegative on the positive bases. The proof of `autocorrelation` obtains the example's
quadratic form directly from the shift identity and B(v,v) >= 0. Only the theorem statements of the
source were read, not its proofs.

References
[Schmudgen2020] Konrad Schmudgen, "Ten Lectures on the Moment Problem", arXiv preprint, 2020,
  arXiv:2008.12698.
-/

noncomputable section
open Finset Real
namespace GK.MixtureTest

/-- We allow a zero amplitude. The remaining amplitudes are nonnegative.
Bases are strictly positive, and may equal one (a constant term).
A sequence y is a positive mixture of geometric sequences if, for some finite n, y k = sum_i a_i *
r_i^k for all k, with amplitudes a_i >= 0 and bases r_i > 0. (n = 0 gives y = 0.) -/
def Model (y : ℕ → ℝ) : Prop :=
  ∃ (n : ℕ) (a r : Fin n → ℝ), (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < r i) ∧
    ∀ k, y k = ∑ i, a i * (r i)^k

/-- On a fixed q-grid, a sum of GK power models is a moment sequence.
Concretely, the GK power model exp(c) * t^m at t = q^k equals exp(c) * (q^m)^k, a geometric sequence
with amplitude exp(c) > 0 and base q^m > 0. -/
theorem powers {q : ℝ} (hq : 0 < q) (n : ℕ) (m c : Fin n → ℝ) :
    Model (fun k => ∑ i, (uniform geometric geometric (m i) (c i)
      ⟨q^k, pow_pos hq k⟩).val) := by
  refine ⟨n, fun i => exp (c i), fun i => q ^ (m i),
    fun i => (exp_pos _).le, fun i => Real.rpow_pos_of_pos hq _, ?_⟩
  intro k
  refine sum_congr rfl fun i _ => ?_
  -- Unfold the power model: exp(c) * (q^k)^m, and use (q^k)^m = (q^m)^k (power rules for a positive
  -- base) to read it as a geometric sequence.
  rw [Fit.power_model]
  change exp (c i) * (q ^ k) ^ (m i) = _
  rw [← Real.rpow_natCast_mul hq.le, mul_comm (k : ℝ), Real.rpow_mul_natCast hq.le]

/-- Uniform sampling of GK exponential responses uses the same moment test.
Concretely, exp(m t + c) at t = h k equals exp(c) * (exp(m h))^k, geometric with base exp(m h) > 0. -/
theorem exponentials (h : ℝ) (n : ℕ) (m c : Fin n → ℝ) :
    Model (fun k => ∑ i, (uniform classical geometric (m i) (c i) (h*k)).val) := by
  refine ⟨n, fun i => exp (c i), fun i => exp (m i * h),
    fun i => (exp_pos _).le, fun i => exp_pos _, ?_⟩
  intro k
  refine sum_congr rfl fun i _ => ?_
  -- exp(m * (h k) + c) = exp(c) * exp(m h)^k: combine the exponentials, then the exponent identity
  -- m (h k) + c = c + k (m h) is checked by `ring`.
  rw [Fit.exponential_model, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

/-- A geometric mode is itself a time-scale signal, with its actual derivative.
On the grid q^k with q > 1, the function x^p has Hilger derivative at q^k equal to the divided
difference of x^p between q^k and q^(k+1): ((q^p)^(k+1) - (q^p)^k)/(q^(k+1) - q^k). It is the
q-difference quotient, rewritten with (q^j)^p = (q^p)^j. -/
theorem mode_delta {q : ℝ} (hq : 1 < q) (p : ℝ) (k : ℕ) :
    Hilger.HasDelta (Hilger.geometricGrid hq) (fun x => x ^ p)
      (((q ^ p)^ (k+1) - (q ^ p)^k) / (q^(k+1) - q^k)) (q^k) := by
  have h : 0 ≤ q := le_trans zero_le_one hq.le
  -- Since q > 1, both (q^j)^p and (q^p)^j equal exp(p * j * log q).
  have e (j : ℕ) : (q^j)^p = (q^p)^j := by
    rw [← Real.rpow_natCast_mul h, mul_comm (j : ℝ), Real.rpow_mul_natCast h]
  -- Each q^k is isolated in the grid and its next point is q^(k+1), so relative continuity is
  -- automatic and the Hilger derivative is the forward divided difference to q^(k+1), also called
  -- the Jackson q-difference quotient. Rewrite its value with the identity above.
  have a := Hilger.geometric_delta hq (fun x => x ^ p) k
  rw [Jackson.D, ← pow_succ', e, e] at a
  exact a

variable {y : ℕ → ℝ}

/-- Positivity of the functional, for any finite set of exponents.
If y is a positive mixture and b is a weight vector on the index set s whose polynomial is >= 0 for
every r > 0, then 0 <= sum_k b_k y_k. Reason: the sum equals sum_i a_i b(r_i), and each term is a
product of nonnegatives. -/
theorem positive (hy : Model y) (s : Finset ℕ) (b : ℕ → ℝ)
    (hb : ∀ r : ℝ, 0 < r → 0 ≤ ∑ k ∈ s, b k * r^k) :
    0 ≤ ∑ k ∈ s, b k * y k := by
  -- Substitute y k = sum_i a_i r_i^k and swap the two finite sums, so the total is a sum over
  -- mixture components i of a_i * (sum_k b_k r_i^k).
  obtain ⟨n,a,r,ha,hr,h⟩ := hy
  simp_rw [h, mul_sum]
  rw [sum_comm]
  -- Each component contributes a_i * b(r_i) >= 0: a_i >= 0, and b(r_i) >= 0 by the hypothesis since
  -- r_i > 0.
  refine sum_nonneg fun i _ => ?_
  have u := mul_nonneg (ha i) (hb (r i) (hr i))
  rw [mul_sum] at u
  exact le_trans u (sum_le_sum fun k _ => by exact le_of_eq (by ring))

/-- If the largest witness-weighted sum permitted by the error bounds is negative, no positive mixture
fits. Statement: suppose sum_k b_k r^k >= 0 for every r > 0. If a positive mixture y fits the data
with absolute error at most err k at each tested index, then 0 <= sum_k b_k data_k + sum_k |b_k|
err_k. Each weighted term differs from its data value by at most |b_k| err_k. -/
theorem robust (hy : Model y) (s : Finset ℕ) (b data err : ℕ → ℝ)
    (hb : ∀ r : ℝ, 0 < r → 0 ≤ ∑ k ∈ s, b k * r^k)
    (he : ∀ k ∈ s, |y k - data k| ≤ err k) :
    0 ≤ (∑ k ∈ s, b k * data k) + ∑ k ∈ s, |b k| * err k := by
  -- 0 <= sum b y by `positive`, so it suffices to bound sum b y above by the stated right side,
  -- termwise.
  refine (positive hy s b hb).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  -- Termwise: b_k * y_k <= b_k * data_k + |b_k| * err_k, because b_k (y_k - data_k) <= |b_k| |y_k -
  -- data_k| <= |b_k| err_k.
  have h := mul_le_mul_of_nonneg_left (he k hk) (abs_nonneg (b k))
  rw [← abs_mul] at h
  linarith [(le_abs_self _).trans h]

/-- Synthetic measurements at x = 1,3,9,27,81 or t = 0,1,2,3,4. -/
def data : ℕ → ℝ
  | 0 => 41
  | 1 => 55/9
  | 2 => 1
  | 3 => 55/81
  | 4 => 41/81
  | _ => 0

/-- Coefficients of ((z-1)(9z-1))². -/
def witness : ℕ → ℝ
  | 0 => 1
  | 1 => -20
  | 2 => 118
  | 3 => -180
  | 4 => 81
  | _ => 0

/-- The weighted power sum is the polynomial ((r-1)(9r-1))^2, which is nonnegative for every real r; the
identity is the expansion of the square, checked by `ring`. -/
theorem witness_square (r : ℝ) :
    ∑ k ∈ range 5, witness k * r^k = ((r-1)*(9*r-1))^2 := by
  norm_num [sum_range_succ, witness]
  ring

/-- The data pass the local tests of strict decrease (with positive values) and strict log-convexity:
data(k+1)^2 < data k * data(k+2) for k = 0, 1, 2. The three differences product minus square are
296/81, 2296/729 and 296/6561 by substitution. Lean uses `norm_num` to check the inequalities.
Taking logs gives strictly increasing consecutive log differences. -/
theorem passes_local : (∀ k : ℕ, k < 4 → 0 < data (k+1) ∧ data (k+1) < data k) ∧
    ∀ k : ℕ, k < 3 → data (k+1)^2 < data k * data (k+2) := by
  constructor <;> intro k hk <;> interval_cases k <;> norm_num [data]

/-- `Fits eps u` says that u is within relative error eps of the data at the indices 0..4: |u k - data
k| <= eps * data k. -/
def Fits (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ k ∈ range 5, |u k - data k| ≤ ε * data k

/-- Any positive mixture fitting the data to relative error eps has eps >= 1/10. Proof: apply `robust`
with the witness weights; the weighted data sum is -400/9 and the error term is eps * 4000/9, so 0
<= -400/9 + (4000/9) eps. -/
theorem necessary (hy : Model y) {ε : ℝ} (hf : Fits ε y) : 1/10 ≤ ε := by
  -- Apply `robust` with error radii eps * data k. The witness polynomial is nonnegative on r > 0
  -- because `witness_square` identifies it as a square.
  have b := robust hy (range 5) witness data (fun k => ε * data k)
    (fun r _ => by rw [witness_square]; exact sq_nonneg _) hf
  norm_num [sum_range_succ, witness, data] at b
  linarith

/-- At exactly 10%, the two bases 1/9 and 1 suffice. -/
def boundary (k : ℕ) := (891/20 : ℝ) * (1/9 : ℝ)^k + 11/20

/-- The two-term mixture `boundary` is a positive mixture (amplitudes 891/20 and 11/20, bases 1/9 and
1). -/
theorem boundary_model : Model boundary := by
  refine ⟨2, fun i => if i = 0 then 891/20 else 11/20,
    fun i => if i = 0 then 1/9 else 1, ?_, ?_, ?_⟩
  · intro i; dsimp; split <;> norm_num
  · intro i; dsimp; split <;> norm_num
  · intro k
    -- The second component is constant because 1^k = 1.
    norm_num [Fin.sum_univ_two, boundary]

/-- Exact threshold: some positive mixture fits the data within relative error eps iff eps >= 1/10.
Forward: `necessary`. Backward: `boundary` is within 10%, hence within any larger eps (at each of
the five indices it is 1.1 or 0.9 times the data). -/
theorem threshold (ε : ℝ) : (∃ u, Model u ∧ Fits ε u) ↔ 1/10 ≤ ε := by
  constructor
  · rintro ⟨u, hu, hf⟩
    exact necessary hu hf
  · intro h
    refine ⟨boundary, boundary_model, ?_⟩
    intro k hk
    rw [mem_range] at hk
    interval_cases k <;> rw [abs_le] <;> norm_num [boundary, data] <;> constructor <;> linarith


/-- The same obstruction works for a continuous spectrum. Integrability
is required only at the finitely many tested indices.
Let a_i >= 0 and r_i > 0 on a measure space, with a_i r_i^k integrable at each tested k. If P(z) =
sum_k b_k z^k is nonnegative for z > 0, then the weighted sum of the integrals equals the integral
of a_i * P(r_i), which is nonnegative. -/
theorem integral_positive {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a r : Ω → ℝ) (s : Finset ℕ) (b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 < r i)
    (hi : ∀ k ∈ s, MeasureTheory.Integrable (fun i => a i * r i ^ k) μ)
    (hb : ∀ z : ℝ, 0 < z → 0 ≤ ∑ k ∈ s, b k * z^k) :
    0 ≤ ∑ k ∈ s, b k * (∫ i, a i * r i ^ k ∂μ) := by
  -- Pull each constant b_k inside its integral, then merge the finite sum of integrals into one
  -- integral of the function i -> a_i * (sum_k b_k r_i^k); integrability at the tested indices is
  -- what allows this merge.
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_finset_sum s (fun k hk => (hi k hk).const_mul (b k))]
  -- The integrand is a_i * P(r_i), where P(z) = sum_k b_k z^k; it is nonnegative because a_i >= 0
  -- and P(r_i) >= 0 at each positive base r_i.
  apply MeasureTheory.integral_nonneg
  intro i
  have ht := mul_nonneg (ha i) (hb _ (hr i))
  rw [mul_sum] at ht
  exact ht.trans (sum_le_sum fun k _ => le_of_eq (by ring))

/-- The witness rules out every relative tolerance below 10% for sequences whose witness-weighted sum is
nonnegative, even when that positivity was obtained without a spectral decomposition. Statement: if
a sequence y fits the data to relative error eps and its witness-weighted sum is >= 0, then eps >=
1/10. Positivity is a hypothesis, so this applies to any source of positivity (for example
`autocorrelation`). Proof: bound each positive-weight term using the upper edge of the error band
and each negative-weight term using the lower edge. -/
theorem from_witness {ε : ℝ} (hf : Fits ε y)
    (h : 0 ≤ ∑ k ∈ range 5, witness k * y k) : 1/10 ≤ ε := by
  -- Positive weights (indices 0, 2, 4) are bounded using the upper edge y k <= (1 + eps) data k;
  -- negative weights (indices 1, 3) use the lower edge y k >= (1 - eps) data k.
  have h0 := (abs_le.mp (hf 0 (by decide))).2
  have h1 := (abs_le.mp (hf 1 (by decide))).1
  have h2 := (abs_le.mp (hf 2 (by decide))).2
  have h3 := (abs_le.mp (hf 3 (by decide))).1
  have h4 := (abs_le.mp (hf 4 (by decide))).2
  -- The upper bound on the weighted sum is -400/9 + (4000/9) * eps. Since the sum is nonnegative,
  -- linear arithmetic gives eps >= 1/10.
  norm_num [sum_range_succ, data, witness] at h0 h1 h2 h3 h4 h
  linarith

/-- Let x_i be the state after i equal steps of a self-adjoint evolution.
The scalar correlation measured against the initial state is y_i. Self-adjointness
moves one step across the pairing. The squared-filter identity then bypasses the
spectral theorem, even for negative eigenvalues.
Let x i be a sequence of vectors and B a real bilinear form with B(v,v) >= 0, and assume B(x(i+1), x
j) = B(x i, x(j+1)) (for example, take x i = A^i x 0 for a self-adjoint A and B the inner product).
Then 0 <= sum_k witness_k * B(x 0, x k). Set v = x 0 - 10 x 1 + 9 x 2. Expanding B(v,v) and moving
indices across the pairing gives the witness sum after collecting terms of equal total index; the
coefficients are those of p(z)^2 for p(z) = 1 - 10 z + 9 z^2, for instance 118 = (-10)^2 + 2*9 for
z^2. No spectral theorem is used. -/
theorem autocorrelation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    (x : ℕ → V) (hs : ∀ i j, B (x (i+1)) (x j) = B (x i) (x (j+1))) :
    0 ≤ ∑ k ∈ range 5, witness k * B (x 0) (x k) := by
  -- Apply B(v,v) >= 0 to v = x 0 - 10 x 1 + 9 x 2, using the coefficients of p(z) = (z-1)(9z-1).
  have h := hB (x 0 - (10 : ℝ) • x 1 + (9 : ℝ) • x 2)
  -- Expand B v v by bilinearity into nine terms B(x i, x j).
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h
  -- Moving steps across the pairing: B(x i, x j) = B(x 0, x (j+i)), by induction on i using the
  -- shift hypothesis.
  have e : ∀ i j, B (x i) (x j) = B (x 0) (x (j+i)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro j
      rw [hs, ih, show j+1+i=j+i.succ by omega]
  -- Use i = 1 and 2 to collapse the nine terms to B(x 0, x k) for k = 0..4 with weights 1, -20,
  -- 118, -180, 81 (the coefficients of p(z)^2); the last step is then linear arithmetic.
  have a (j : ℕ) := e 1 j
  have b (j : ℕ) := e 2 j
  norm_num [sum_range_succ, witness, a, b] at h ⊢
  linarith

end GK.MixtureTest
