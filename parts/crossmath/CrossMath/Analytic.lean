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

def energy (γ : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ‖(↑(i+1) : ℂ) * γ (i+1)‖^2

def mass (β : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ‖β i‖^2

/-- Finite Cauchy–Schwarz with the second sequence reversed. -/
theorem convolution_bound (u v : ℕ → ℂ) (k : ℕ) :
    ‖∑ i ∈ range k, u i * v (k-1-i)‖^2 ≤
      (∑ i ∈ range k, ‖u i‖^2) * ∑ i ∈ range k, ‖v i‖^2 := by
  calc
    _ ≤ (∑ i ∈ range k, ‖u i * v (k-1-i)‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ i ∈ range k, ‖u i‖ * ‖v (k-1-i)‖)^2 := by simp only [norm_mul]
    _ ≤ (∑ i ∈ range k, ‖u i‖^2) * ∑ i ∈ range k, ‖v (k-1-i)‖^2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [sum_range_reflect (fun i => ‖v i‖^2)]

theorem ExpRec.step {γ β : ℕ → ℂ} (h : ExpRec γ β) (n : ℕ) :
    ((n : ℝ)+1)^2 * ‖β (n+1)‖^2 ≤ energy γ (n+1) * mass β n := by
  have c := convolution_bound (fun i => (↑(i+1) : ℂ) * γ (i+1)) β (n+1)
  rw [← h.2 _ (Nat.succ_pos _), norm_mul, Complex.norm_natCast, Nat.cast_succ, mul_pow] at c
  exact c

/-- The normalized Milin functional telescopes in the energy of γ. -/
theorem milin_step (γ : ℕ → ℂ) (n : ℕ) :
    milin γ (n+1) / ((n : ℝ)+1+1) = milin γ n / ((n : ℝ)+1) +
      (energy γ (n+1) - ((n : ℝ)+1)) / (((n : ℝ)+1)*((n : ℝ)+1+1)) := by
  have hn : (∑ _i ∈ range (n+1), (1 : ℝ)) = (n : ℝ)+1 := by simp
  have extend : milin γ n =
      ∑ i ∈ range (n+1), ((n : ℝ)-i) * (((i : ℝ)+1)*‖γ (i+1)‖^2 - 1 / (i+1 : ℝ)) := by
    simp [milin, sum_range_succ]
  have e : energy γ (n+1) - ((n : ℝ)+1) =
      ∑ i ∈ range (n+1), (‖(↑(i+1) : ℂ) * γ (i+1)‖^2 - 1) := by
    rw [sum_sub_distrib, hn, energy]
  rw [e, extend, milin, sum_div, sum_div, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [norm_mul, Complex.norm_natCast]
  simp only [Nat.cast_add, Nat.cast_one]
  have hi : 0 < (i : ℝ) + 1 := by positivity
  have hk : 0 < (n : ℝ) + 1 := by positivity
  have hm : 0 < (n : ℝ) + 1 + 1 := by positivity
  field_simp
  ring

private theorem mass_increment {k A B p : ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (h : k^2 * p ≤ A * B) :
    B + p ≤ B * ((k+1)/k) * Real.exp ((A-k)/(k*(k+1))) := by
  have hk1 : 0 < k+1 := by positivity
  calc
    B + p ≤ B + A * B / k^2 := by
      apply add_le_add_right
      rw [le_div_iff₀ (by positivity), mul_comm p]
      exact h
    _ = B * ((k+1)/k) * ((A-k)/(k*(k+1)) + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

/-- Second Lebedev–Milin inequality, valid at every order, including zero. -/
theorem lebedev_milin {γ β : ℕ → ℂ} (h : ExpRec γ β) (n : ℕ) :
    mass β n ≤ ((n : ℝ)+1) * Real.exp (milin γ n / ((n : ℝ)+1)) := by
  induction n with
  | zero => simp [mass, milin, h.1]
  | succ n ih =>
    have hn : 0 < (n : ℝ)+1 := by positivity
    have hb : 0 ≤ mass β n := sum_nonneg fun _ _ => sq_nonneg _
    have add : mass β (n+1) = mass β n + ‖β (n+1)‖^2 := sum_range_succ _ _
    rw [add, Nat.cast_succ, milin_step, Real.exp_add]
    apply (mass_increment hn hb (h.step n)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply (mul_le_mul_of_nonneg_right ih (show 0 ≤ ((n : ℝ)+1+1)/((n : ℝ)+1) by
      positivity)).trans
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

theorem bieberbach_of_robertson {β : ℕ → ℂ} {n : ℕ} (h : mass β n ≤ (n : ℝ)+1) :
    ‖coeff β n‖ ≤ (n : ℝ)+1 := by
  have c : ‖coeff β n‖^2 ≤ mass β n * mass β n := by
    simpa only [coeff, mass, Nat.add_sub_cancel] using convolution_bound β β (n+1)
  refine le_trans ?_ h
  have hp : 0 ≤ mass β n := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- The finite coefficient implication used in the Bieberbach proof. -/
theorem bieberbach_of_milin {γ β : ℕ → ℂ} {n : ℕ} (h : ExpRec γ β)
    (hm : milin γ n ≤ 0) : ‖coeff β n‖ ≤ (n : ℝ)+1 :=
  bieberbach_of_robertson (robertson_of_milin h hm)

def koebeLog (i : ℕ) : ℂ := (i : ℂ)⁻¹

theorem koebe_rec : ExpRec koebeLog (fun _ => 1) := by
  refine ⟨rfl, fun k _ => ?_⟩
  have e (i : ℕ) : (↑(i+1) : ℂ) * koebeLog (i+1) = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))
  simp only [e, mul_one, sum_const, card_range, nsmul_eq_mul]

theorem koebe_milin (n : ℕ) : milin koebeLog n = 0 := by
  apply sum_eq_zero
  intro i _
  rw [koebeLog, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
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
## The positive derivative in the de Branges argument

Use zero-based weight indices i, so k = i+1. Put qᵢ = -τ'ᵢ/k. In the usual
Loewner chain notation phase i t is κ(t)^k, and u i t is
1/2 + ∑_{j=1}^i j γⱼ(t) κ(t)^(-j). This shifted variable makes the sum
of squares telescope with a zero initial boundary term. We only need each
phase to have modulus one. See Rosenthal, §5, Lemma 5-7.
-/

open scoped RealInnerProductSpace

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
  have hi (i : ℕ) (h : i < n) :
      Tendsto (fun t => (((i : ℝ)+1) * ‖F.γ (i+1) t‖^2 - 1 / (i+1 : ℝ)) * F.τ i t)
        atTop (𝓝 0) := by
    obtain ⟨K,hK⟩ := F.bounded i h
    let M := ((i : ℝ)+1) * K^2 + 1 / (i+1 : ℝ)
    have v : Tendsto (fun t => M * ‖F.τ i t‖) atTop (𝓝 0) := by
      simpa using (F.vanishing i h).norm.const_mul M
    apply squeeze_zero_norm' _ v
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((i : ℝ)+1) * ‖F.γ (i+1) t‖^2),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (i+1 : ℝ))]
    unfold M
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hK t ht) 2) (by positivity)) le_rfl
  have hsum : Tendsto (functional F.γ F.τ n) atTop (𝓝 (∑ _i ∈ range n, (0 : ℝ))) := by
    unfold functional
    exact tendsto_finset_sum _ fun i h => hi i (mem_range.mp h)
  simpa using hsum


private theorem rotate (z a b : ℂ) (hz : ‖z‖ = 1) :
    ⟪z * a, z * b⟫ = ⟪a, b⟫ := by
  have h := norm_add_sq_real (z * a) (z * b)
  rw [← mul_add, norm_mul, norm_mul, norm_mul, hz, one_mul, norm_add_sq_real] at h
  linarith

private def flux (a : ℂ) (τ q : ℝ) : ℝ := (2 * ‖a‖^2 - 1/2) * (τ + q)

/-- Local completion of squares before summing by parts. -/
private theorem flow_square {a b z x : ℂ} {k τ q τ' q' : ℝ}
    (hk : 0 < k) (hz : ‖z‖ = 1) (hx : k • x = z * (b - a))
    (ht : τ - q = τ' + q') :
    k * (2 * ⟪x, z * (b + a)⟫) * τ + (k * ‖x‖^2 - 1/k) * (-k * q) =
      ‖b + a‖^2 * q + (flux b τ' q' - flux a τ q) := by
  have h₁ : k * ⟪x, z * (b + a)⟫ = ‖b‖^2 - ‖a‖^2 := by
    rw [← real_inner_smul_left, hx, rotate _ _ _ hz, inner_sub_left, inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b]
    ring
  have h₂ : k^2 * ‖x‖^2 = ‖b-a‖^2 := by
    rw [← mul_pow, ← Real.norm_of_nonneg hk.le, ← norm_smul, hx, norm_mul, hz, one_mul]
  have h₃ : (k * ‖x‖^2 - 1/k) * (-k * q) = (1 - ‖b-a‖^2)*q := by
    rw [← h₂]
    field_simp
    ring
  rw [h₃, mul_left_comm k, h₁, flux, flux, ← ht, norm_sub_sq_real, norm_add_sq_real]
  ring

variable {n : ℕ}

/-- The differential identity of de Branges at every order, for a flow
satisfying the coefficient and weight equations. -/
theorem Flow.sum_of_squares (F : Flow n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (functional F.γ F.τ n)
      (∑ i ∈ range n, ‖F.u (i+1) t + F.u i t‖^2 * F.q i t) t := by
  let T (i : ℕ) := flux (F.u i t) (F.τ i t) (F.q i t)
  have t0 : T 0 = 0 := by norm_num [T, flux, F.u0 t ht]
  have tn : T n = 0 := by simp [T, flux, F.terminal t ht]
  have tel : (∑ i ∈ range n, (T (i+1) - T i)) = 0 := by rw [sum_range_sub, tn, t0, sub_zero]
  rw [← add_zero (∑ i ∈ range n, ‖F.u (i+1) t + F.u i t‖^2 * F.q i t), ← tel,
    ← sum_add_distrib]
  apply HasDerivAt.fun_sum (A := fun (i : ℕ) x =>
    (((i : ℝ)+1) * ‖F.γ (i+1) x‖^2 - 1 / (i+1 : ℝ)) * F.τ i x)
  intro i hi
  have h := mem_range.mp hi
  have d := (((F.drive i h t ht).norm_sq.const_mul ((i : ℝ)+1)).sub_const
    (1 / (i+1 : ℝ))).mul (F.decay i h t ht)
  exact d.congr_deriv (flow_square (by positivity) (F.phase_unit i h t ht)
    (F.split i h t ht) (F.weights i h t ht))

theorem Flow.monotone (F : Flow n) :
    MonotoneOn (functional F.γ F.τ n) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun _ ht => (F.sum_of_squares ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (F.sum_of_squares (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(F.sum_of_squares ht').deriv]
    exact sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (F.nonneg i (mem_range.mp hi) t ht')

theorem Flow.milin_nonpos (F : Flow n) : milin (fun i => F.γ i 0) n ≤ 0 := by
  have init : milin (fun i => F.γ i 0) n = functional F.γ F.τ n 0 := by
    apply sum_congr rfl
    intro i hi
    rw [F.initial i (mem_range.mp hi), mul_comm]
  rw [init]
  apply ge_of_tendsto F.limit
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact F.monotone (Set.left_mem_Ici) ht ht

/-- The whole implication from Loewner coefficient flow, admissible weights
and decay to the Bieberbach coefficient estimate. -/
theorem Flow.bieberbach (F : Flow n) {β : ℕ → ℂ} (h : ExpRec (fun i => F.γ i 0) β) :
    ‖coeff β n‖ ≤ (n : ℝ)+1 := bieberbach_of_milin h F.milin_nonpos

end CrossMath.Bieberbach

namespace CrossMath.Bieberbach

def koebe (z : ℂ) : ℂ := z / (1-z)^2

theorem koebe_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (n : ℂ) * z^n) (koebe z) :=
  hasSum_coe_mul_geometric_of_norm_lt_one hz

theorem koebe_coeff (n : ℕ) :
    coeff (fun _ => 1) n = (↑(n+1) : ℂ) := by
  simp [coeff]

theorem koebe_injective : Set.InjOn koebe {z : ℂ | ‖z‖ < 1} := by
  intro z hz w hw eq
  have hz' : ‖z‖ < 1 := hz
  have hw' : ‖w‖ < 1 := hw
  have hzw : ‖z*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz'.le).trans_lt hw'
  have aux {x : ℂ} (h : ‖x‖ < 1) : 1 - x ≠ 0 := by
    intro h'
    rw [← sub_eq_zero.mp h', norm_one] at h
    exact lt_irrefl _ h
  have hc := (div_eq_div_iff (pow_ne_zero 2 (aux hz')) (pow_ne_zero 2 (aux hw'))).mp eq
  have h : (z-w)*(1-z*w) = 0 := by linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (aux hzw))

theorem koebe_holomorphic : DifferentiableOn ℂ koebe {z : ℂ | ‖z‖ < 1} := by
  intro z hz
  have h : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz).ne_zero
  apply DifferentiableAt.differentiableWithinAt
  unfold koebe
  apply DifferentiableAt.div
  · exact differentiableAt_id
  · fun_prop
  · exact pow_ne_zero 2 h

theorem koebe_normalized : koebe 0 = 0 ∧ HasDerivAt koebe 1 0 := by
  refine ⟨by simp [koebe], ?_⟩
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

def Space.kernel (D : Space H) (w : ℂ) : H :=
  (InnerProductSpace.toDual ℂ H).symm (D.ev w)

theorem Space.reproducing (D : Space H) (w : ℂ) (x : H) :
    ⟪D.kernel w, x⟫ = D.ev w x := InnerProductSpace.toDual_symm_apply

theorem Space.kernel_unique (D : Space H) (w : ℂ) (y : H)
    (h : ∀ x, ⟪y, x⟫ = D.ev w x) : y = D.kernel w := by
  apply (InnerProductSpace.toDual ℂ H).injective
  apply ContinuousLinearMap.ext
  intro x
  rw [InnerProductSpace.toDual_apply, InnerProductSpace.toDual_apply, h, D.reproducing]

theorem Space.hermitian (D : Space H) (z w : ℂ) :
    conj (D.ev z (D.kernel w)) = D.ev w (D.kernel z) := by
  rw [← D.reproducing, ← D.reproducing, inner_conj_symm]

theorem Space.evaluation_bound (D : Space H) (w : ℂ) (x : H) :
    ‖D.ev w x‖ ≤ ‖D.kernel w‖ * ‖x‖ := by
  rw [← D.reproducing]
  exact norm_inner_le_norm _ _

/-- The affine polynomials with norm squared equal to |a|² + |b|². -/
abbrev Two := EuclideanSpace ℂ (Fin 2)

def affineEval (z : ℂ) : Two →L[ℂ] ℂ := EuclideanSpace.proj 0 + z • EuclideanSpace.proj 1

theorem affineEval_apply (z : ℂ) (x : Two) : affineEval z x = x 0 + z * x 1 := rfl

theorem pair_norm (a b : ℂ) : ‖(!₂[a, b] : Two)‖ = Real.sqrt (‖a‖^2 + ‖b‖^2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rfl

def affine : Space Two where
  ev := affineEval
  faithful := by
    intro x y h
    simp only [affineEval_apply] at h
    have h₀ : x 0 = y 0 := by simpa using h 0
    have h₁ : x 1 = y 1 := by simpa [h₀] using h 1
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)
  entire := by
    intro x
    simp only [affineEval_apply]
    fun_prop
  flip := by
    intro x w _ hw
    rw [affineEval_apply] at hw
    have e : x 0 = -(w * x 1) := eq_neg_of_add_eq_zero_left hw
    refine ⟨!₂[-(conj w * x 1), x 1], ?_, ?_⟩
    · rw [pair_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, e]
      simp only [norm_neg, norm_mul, Complex.norm_conj]
    · intro z
      change (z-w) * (-(conj w * x 1) + z * x 1) = (z-conj w) * (x 0 + z * x 1)
      rw [e]
      ring
  reflect := by
    intro x
    refine ⟨!₂[conj (x 0), conj (x 1)], ?_, ?_⟩
    · rw [pair_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Complex.norm_conj]
    · intro z
      change conj (x 0) + z * conj (x 1) = conj (x 0 + conj z * x 1)
      simp

theorem affine_kernel (w : ℂ) : affine.kernel w = !₂[(1 : ℂ), conj w] := by
  symm
  apply affine.kernel_unique
  intro x
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change ⟪(1 : ℂ), x 0⟫ + ⟪conj w, x 1⟫ = x 0 + w * x 1
  simp [mul_comm]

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

def partialSum (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, a i

def Cesaro (a : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ range n, partialSum a (i+1)) / n) atTop (𝓝 s)

def Abel (a : ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ r : ℝ, 0 ≤ r → r < 1 → HasSum (fun i => a i * r^i) (F r)) ∧
    Tendsto F (𝓝[<] 1) (𝓝 s)

theorem ordinary_terms {a : ℕ → ℝ} {s : ℝ} (h : Tendsto (partialSum a) atTop (𝓝 s)) :
    Tendsto a atTop (𝓝 0) := by
  have h' := ((tendsto_add_atTop_iff_nat 1).mpr h).sub h
  simpa only [partialSum, sum_range_succ, add_sub_cancel_left, sub_self] using h'

def grandi (n : ℕ) : ℝ := (-1)^n

theorem grandi_diverges (s : ℝ) : ¬Tendsto (partialSum grandi) atTop (𝓝 s) := by
  intro h
  have e : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa [grandi, norm_pow] using (ordinary_terms h).norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds e)

theorem positives_diverge (s : ℝ) :
    ¬Tendsto (partialSum (fun n => (n : ℝ)+1)) atTop (𝓝 s) := by
  intro h
  have e : (1 : ℝ) ≤ 0 := ge_of_tendsto (ordinary_terms h)
    (Eventually.of_forall fun n => le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1)) e

theorem grandi_abel : Abel grandi (1/2) := by
  refine ⟨fun r => (1 - -r)⁻¹, ?_, ?_⟩
  · intro r hr hr'
    have h : ‖-r‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg hr]; exact hr'
    simpa only [grandi, neg_eq_neg_one_mul r, mul_pow] using
      hasSum_geometric_of_norm_lt_one h
  · have h : ContinuousAt (fun r : ℝ => (1 - -r)⁻¹) 1 := by
      apply ContinuousAt.inv₀
      · fun_prop
      · norm_num
    apply tendsto_nhdsWithin_of_tendsto_nhds
    convert h.tendsto using 2
    norm_num

theorem grandi_partial (n : ℕ) : partialSum grandi n = (1 - (-1)^n) / 2 := by
  unfold partialSum grandi
  rw [geom_sum_eq (by norm_num : (-1 : ℝ) ≠ 1)]
  ring

theorem grandi_cesaro : Cesaro grandi (1/2) := by
  have h (n : ℕ) : (∑ i ∈ range n, partialSum grandi (i+1)) =
      (n : ℝ)/2 + partialSum grandi n / 2 := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih => rw [sum_range_succ, ih, grandi_partial, grandi_partial,
        Nat.cast_succ, pow_succ]; ring
  have hn (n : ℕ) : ‖partialSum grandi n‖ ≤ 1 := by
    rw [grandi_partial, norm_div]
    have hb := norm_sub_le (1 : ℝ) ((-1)^n)
    rw [norm_pow] at hb
    norm_num at hb ⊢
    linarith
  have t : Tendsto (fun n : ℕ => partialSum grandi n / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (hn n) (Nat.cast_nonneg _)
  have g := (t.div_const 2).const_add (1/2)
  rw [zero_div, add_zero] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  rw [h]
  have : (n : ℝ) ≠ 0 := by positivity
  rw [add_div, div_right_comm (n : ℝ) 2 (n : ℝ), div_self this,
    div_right_comm (partialSum grandi n)]

/-!
## Ramanujan summation of polynomial inputs

Here the series starts at 1. For R(x)-R(x+1)=f(x), the value is R(1),
normalized by ∫_[a,a+1] R = 0. The polynomial restriction excludes periodic
ambiguity. The convention of Candelpergher, Ramanujan Summation of Divergent
Series (2017), https://doi.org/10.1007/978-3-319-63630-6, uses a = 1.
-/

open Polynomial
open MeasureTheory

private theorem poly_continuous (P : ℝ[X]) : Continuous (fun x => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a => simp only [eval_monomial]; fun_prop

def Ramanujan (a : ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ P : ℝ[X], (∀ x, P.eval x - P.eval (x+1) = f x) ∧
    (∫ x in a..a+1, P.eval x) = 0 ∧ P.eval 1 = s

theorem difference_constant {P Q : ℝ[X]}
    (h : ∀ x : ℝ, P.eval x - P.eval (x+1) = Q.eval x - Q.eval (x+1))
    (x : ℝ) : P.eval x - Q.eval x = P.eval 1 - Q.eval 1 := by
  have e : P - Q = C (P.eval 0 - Q.eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨n, rfl⟩
    change (P - Q).eval (n : ℝ) = (C (P.eval 0 - Q.eval 0)).eval (n : ℝ)
    rw [eval_sub, eval_C]
    induction n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ]
      linarith [h n]
  rw [← eval_sub, ← eval_sub, e, eval_C, eval_C]

/-- Dependence on the lower endpoint is itself an ordinary integral. -/
theorem Ramanujan.change_origin {a b s t : ℝ} {f : ℝ → ℝ}
    (hs : Ramanujan a f s) (ht : Ramanujan b f t) :
    t - s = ∫ x in a..b, f x := by
  obtain ⟨P,hP,p,rfl⟩ := hs
  obtain ⟨Q,hQ,q,rfl⟩ := ht
  have hp (u v : ℝ) : IntervalIntegrable (fun x => P.eval x) volume u v :=
    (poly_continuous P).intervalIntegrable _ _
  have hq (u v : ℝ) : IntervalIntegrable (fun x => Q.eval x) volume u v :=
    (poly_continuous Q).intervalIntegrable _ _
  have diff := difference_constant (P := Q) (Q := P) fun x => (hQ x).trans (hP x).symm
  have h₁ : (∫ x in b..b+1, Q.eval x - P.eval x) = Q.eval 1 - P.eval 1 := by
    have const : (fun x => Q.eval x - P.eval x) = fun _ : ℝ => Q.eval 1 - P.eval 1 := funext diff
    rw [const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_sub (hq _ _) (hp _ _), q] at h₁
  have h₂ : (∫ x in a..b, f x) = (∫ x in a..a+1, P.eval x) - ∫ x in b..b+1, P.eval x := by
    have e : f = fun x => P.eval x - P.eval (x+1) := (funext hP).symm
    have hg : Continuous (fun x : ℝ => P.eval (x+1)) :=
      (poly_continuous P).comp (continuous_id.add (continuous_const (y := (1 : ℝ))))
    rw [e]
    change (∫ x in a..b, P.eval x - P.eval (x+1)) = _
    rw [intervalIntegral.integral_sub (hp _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_right (fun x => P.eval x) 1,
      intervalIntegral.integral_interval_sub_interval_comm (hp _ _) (hp _ _) (hp _ _)]
  rw [h₂, p, h₁]

theorem Ramanujan.unique {a s t : ℝ} {f : ℝ → ℝ} (hs : Ramanujan a f s)
    (ht : Ramanujan a f t) : s = t := by
  have g := ht.change_origin hs
  rw [intervalIntegral.integral_same] at g
  exact sub_eq_zero.mp g

/-- A single formula covers every affine summand and every real origin. -/
theorem ramanujan_affine (a b c : ℝ) :
    Ramanujan a (fun x => b*x + c) (b * (a^2/2 - 1/12) + c * (a-1/2)) := by
  let d := b * (a^2/2 - 1/12) + c * (a+1/2)
  let P : ℝ[X] := C (-b/2)*X^2 + C (b/2-c)*X + C d
  have evalP : (fun x => P.eval x) = fun x => (-b/2)*x^2 + (b/2-c)*x + d := by
    funext x
    simp [P]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x
    simp [P]
    ring
  · rw [evalP]
    have h₁ : Continuous (fun x : ℝ => (-b/2)*x^2) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => (b/2-c)*x) := by fun_prop
    rw [intervalIntegral.integral_add ((h₁.fun_add h₂).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    unfold d
    norm_num
    ring
  · simp [P,d]
    ring

theorem positives_origin_one : Ramanujan 1 id (5/12) := by
  convert ramanujan_affine 1 1 0 using 1
  · funext x; simp
  · norm_num

theorem positives_origin_zero : Ramanujan 0 id (-1/12) := by
  convert ramanujan_affine 0 1 0 using 1
  · funext x; simp
  · norm_num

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
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have aux (i : ℕ) : ∃ P : ℝ[X], i < n →
        ∀ x : ℝ, P.eval x - P.eval (x+1) = x^i := by
      by_cases hi : i < n
      · obtain ⟨P,hP⟩ := ih i hi
        exact ⟨P, fun _ => hP⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose P hP using aux
    let R := ∑ i ∈ range n, P i * C (↑((n+1).choose i) : ℝ)
    refine ⟨C (-1/((n : ℝ)+1)) * (X^(n+1) + R), fun x => ?_⟩
    have d : R.eval x - R.eval (x+1) = ∑ i ∈ range n, x^i * (↑((n+1).choose i) : ℝ) := by
      unfold R
      rw [eval_finset_sum, eval_finset_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      rw [eval_mul, eval_mul, eval_C, eval_C, ← sub_mul, hP i (mem_range.mp hi)]
    have b := add_pow x 1 (n+1)
    rw [sum_range_succ, sum_range_succ] at b
    simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_succ_self_right,
      Nat.cast_add, Nat.cast_one] at b
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
    rw [b, ← d]
    have hn : 0 < (n : ℝ)+1 := by positivity
    field_simp
    ring

theorem polynomial_primitive (Q : ℝ[X]) :
    ∃ P : ℝ[X], ∀ x : ℝ, P.eval x - P.eval (x+1) = Q.eval x := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    refine ⟨P+Q, fun x => ?_⟩
    simp only [eval_add]
    linarith [hP x, hQ x]
  | monomial n a =>
    obtain ⟨P,hP⟩ := power_primitive n
    refine ⟨C a * P, fun x => ?_⟩
    rw [eval_mul, eval_mul, eval_C, eval_C, ← mul_sub, hP, eval_monomial]

/-- Existence and uniqueness for every polynomial, at every normalization. -/
theorem polynomial_sum (a : ℝ) (Q : ℝ[X]) :
    ∃! s, Ramanujan a (fun x => Q.eval x) s := by
  obtain ⟨P,hP⟩ := polynomial_primitive Q
  let c := ∫ x in a..a+1, P.eval x
  have hs : Ramanujan a (fun x => Q.eval x) ((P-C c).eval 1) := by
    refine ⟨P - C c, fun x => ?_, ?_, rfl⟩
    · simp only [eval_sub, eval_C]
      linarith [hP x]
    · simp only [eval_sub, eval_C]
      rw [intervalIntegral.integral_sub ((poly_continuous P).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
      change c - _ = 0
      ring
  exact ⟨_, hs, fun _ h => h.unique hs⟩

end CrossMath.Divergence

namespace CrossMath.Bieberbach

/-- The array used above really gives the Taylor series of z B² at every
point where B has the indicated absolutely convergent expansion. -/
theorem coeff_series {β : ℕ → ℂ} {z B : ℂ}
    (h : HasSum (fun i => β i * z^i) B) (ha : Summable (fun i => ‖β i * z^i‖)) :
    HasSum (fun n => coeff β n * z^(n+1)) (z * B^2) := by
  have c := (hasSum_sum_range_mul_of_summable_norm ha ha).mul_right z
  rw [h.tsum_eq] at c
  convert c using 1
  · funext n
    rw [coeff, sum_mul, sum_mul]
    apply sum_congr rfl
    intro i hi
    have p : z^i * z^(n-i) = z^n := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [pow_succ, ← p]
    ring
  · ring

end CrossMath.Bieberbach

namespace CrossMath.Divergence

theorem Cesaro.regular {a : ℕ → ℝ} {s : ℝ} (h : Tendsto (partialSum a) atTop (𝓝 s)) :
    Cesaro a s := by
  simpa only [Cesaro, div_eq_inv_mul] using ((tendsto_add_atTop_iff_nat 1).mpr h).cesaro

theorem Cesaro.unique {a : ℕ → ℝ} {s t : ℝ} (hs : Cesaro a s) (ht : Cesaro a t) :
    s = t := tendsto_nhds_unique hs ht

theorem Abel.unique {a : ℕ → ℝ} {s t : ℝ} (hs : Abel a s) (ht : Abel a t) : s = t := by
  obtain ⟨f, hf, hs⟩ := hs
  obtain ⟨g, hg, ht⟩ := ht
  refine tendsto_nhds_unique (hs.congr' ?_) ht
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
    intro i hi t _
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    norm_num [koebeLog]
  drive := by
    intro i hi t _
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    convert hasDerivAt_const t (koebeLog (0+1)) using 1
    norm_num
  decay := by
    intro i hi t _
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simpa using (hasDerivAt_id' t).neg.exp
  nonneg := by
    intro i _ t _
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  weights := by intro i _ t _; simp
  terminal := by intro t _; simp
  initial := by
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simp
  bounded := by intro i _; exact ⟨‖koebeLog (i+1)‖, fun _ _ => le_rfl⟩
  vanishing := by
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero

theorem koebe_flow_order_one : ‖coeff (fun _ => 1) 1‖ ≤ (1 : ℝ) + 1 := by
  simpa using koebeOneFlow.bieberbach (β := fun _ => 1) koebe_rec

end CrossMath.Bieberbach
