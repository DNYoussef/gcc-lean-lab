import GrossmanKatz
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Algebra.Tropical.Lattice

/-!
# Maslov dequantization

At temperature h>0, pull positive ordinary addition and multiplication
back through x ↦ exp(x/h). Positive multiplication becomes addition of
coordinates. Positive addition becomes a smooth maximum. The finite
temperature arithmetic is non-idempotent. The endpoint is a max-plus
semiring with its own zero, minus infinity.

The direction of the map matters. Section 2 of [Litvinov2005] takes
positive numbers to scores by multiplying their logarithms by h. Our
`chart` goes back. Adding scores therefore multiplies positive numbers.
Adding positive numbers induces `plus` on scores. Equal inputs x give
x + h log 2, so this last operation still counts both copies.

Section 4 of [Blanchard2019] factors out the largest exponential.
Here we compare the sum directly with that term and with the number of
terms times that term. Taking h times the logarithm gives a bound on the
excess over the maximum that tends to zero with h. This is a right limit
on real scores. We introduce minus infinity separately as the max-plus zero.

## References
[Litvinov2005] G. L. Litvinov, "The Maslov Dequantization, Idempotent and
Tropical Mathematics: a Very Brief Introduction", 2005, arXiv:math/0501038.
[Blanchard2019] P. Blanchard, D. J. Higham and N. J. Higham, "Accurate
Computation of the Log-Sum-Exp and Softmax Functions", 2019, arXiv:1909.03469.
-/
noncomputable section
open Filter Topology Finset
namespace GK.Maslov

/-- At positive temperature encode x by exp(x/h). The inverse takes h times the logarithm, since h is
nonzero. -/
def chart (h : ℝ) (hh : 0 < h) : Scale GK.Pos where
  toFun x := geometric (x / h)
  invFun y := h * geometric.symm y
  left_inv x := by simp [mul_div_cancel₀ _ hh.ne']
  right_inv y := by dsimp only; rw [mul_div_cancel_left₀ _ hh.ne', Equiv.apply_symm_apply]

/-- Lean defines this for every real h. At zero it returns zero, whatever the inputs. For h positive we
use the chart to add weights. The resulting score tends to the maximum of the scores as h approaches
zero from above. -/
def plus (h x y : ℝ) : ℝ :=
  h * Real.log (Real.exp (x / h) + Real.exp (y / h))

/-- Ordinary addition stays within the positive reals, so its result can be decoded. -/
def posSum (x y : GK.Pos) : GK.Pos := ⟨x.val + y.val, add_pos x.property y.property⟩

variable {h : ℝ}

/-- For h positive the weight of a smooth sum is the sum of the two weights. -/
theorem chart_plus (hh : 0 < h) (x y : ℝ) :
    chart h hh (plus h x y) = posSum (chart h hh x) (chart h hh y) := by
  -- Compare positive numbers by their real values.
  apply Subtype.ext
  change Real.exp (h * Real.log (Real.exp (x/h) + Real.exp (y/h)) / h) = _
  -- Cancel h. The sum is positive, so exponentiation undoes its logarithm.
  rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_log (by positivity)]
  rfl

/-- For h positive the exponential addition law turns a sum of scores into a product of weights. -/
theorem chart_mul (hh : 0 < h) (x y : ℝ) :
    (chart h hh (x+y)).val = (chart h hh x).val * (chart h hh y).val := by
  change Real.exp ((x+y)/h) = Real.exp (x/h) * Real.exp (y/h)
  rw [add_div, Real.exp_add]

/-- GK addition on the positive realm of this chart is ordinary multiplication. -/
theorem generated_add (hh : 0 < h) (x y : GK.Pos) :
    (GK.add (chart h hh) x y).val = x.val * y.val := by
  rw [GK.add, chart_mul hh, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- At positive temperature either grouping gives the same sum of three weights. Injectivity gives
equality of scores. -/
theorem plus_assoc (hh : 0 < h) (x y z : ℝ) :
    plus h (plus h x y) z = plus h x (plus h y z) := by
  apply (chart h hh).injective
  simp only [chart_plus hh]
  exact Subtype.ext (add_assoc _ _ _)

/-- Exchanging the two exponentials preserves their sum for every real h in Lean's total arithmetic. -/
theorem plus_comm (h x y : ℝ) : plus h x y = plus h y x := by
  rw [plus, plus, add_comm]

/-- For h positive, adding z to both inputs shifts the smooth sum by z. -/
theorem plus_shift (hh : 0 < h) (x y z : ℝ) :
    plus h (x+z) (y+z) = plus h x y + z := by
  -- Move to weights, where a common shift multiplies both summands by the same factor.
  apply (chart h hh).injective
  apply Subtype.ext
  rw [chart_plus hh, chart_mul hh, chart_plus hh]
  -- Distribute that factor over the sum.
  simp only [posSum, chart_mul hh, add_mul]

/-- For h positive, smoothing two scores raises their maximum by at most h times log 2. -/
theorem plus_bounds (hh : 0 < h) (x y : ℝ) :
    max x y ≤ plus h x y ∧ plus h x y ≤ max x y + h * Real.log 2 := by
  -- Division by positive h and exponentiation preserve both comparisons with the maximum.
  have hx := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left x y) hh.le)
  have hy := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right x y) hh.le)
  let S := Real.exp (x/h) + Real.exp (y/h)
  have hs : 0 < S := by unfold S; positivity
  -- Whichever score is larger supplies one summand. The other is positive.
  have hlow : Real.exp (max x y / h) ≤ S := by
    unfold S
    rcases le_total x y with hxy|hyx
    · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  -- Both terms are bounded by the largest weight, giving the factor two.
  have hhigh : S ≤ Real.exp (max x y / h) * 2 := by unfold S; linarith
  -- Taking logs and multiplying by positive h preserves the bounds.
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) hlow) hh.le
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_log hs hhigh) hh.le
  -- The log cancels the exponential and splits the factor two off as an additive error.
  rw [Real.log_exp, mul_div_cancel₀ _ hh.ne'] at hl
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp,
      mul_add, mul_div_cancel₀ _ hh.ne'] at hu
  exact ⟨hl,hu⟩

/-- For fixed scores the smooth sum tends to their maximum as h approaches zero from above. -/
theorem dequantize (x y : ℝ) : Tendsto (fun h => plus h x y) (𝓝[>] 0) (𝓝 (max x y)) := by
  -- The upper bound is continuous at zero, with value equal to the lower bound.
  have hu : Tendsto (fun h : ℝ => max x y + h * Real.log 2) (𝓝[>] 0) (𝓝 (max x y)) :=
    by simpa using (continuous_const.add (continuous_id.mul continuous_const) :
      Continuous (fun h : ℝ => max x y + h * Real.log 2)).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
  -- Squeeze on the positive side where both inequalities hold.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (eventually_mem_nhdsWithin.mono (fun _ hh => (plus_bounds hh x y).1))
    (eventually_mem_nhdsWithin.mono (fun _ hh => (plus_bounds hh x y).2))

section Finite

variable {ι : Type*} {s : Finset ι}

/-- Logarithmic partition sum used for a finite family of scores. -/
def smoothMax (h : ℝ) (s : Finset ι) (f : ι → ℝ) :=
  h * Real.log (∑ i ∈ s, Real.exp (f i / h))

/-- For h positive and a nonempty finite index set, smoothing raises the maximum by at most h times the
log of the number of indices. -/
theorem finite_bounds (hh : 0 < h) (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs f ≤ smoothMax h s f ∧
    smoothMax h s f ≤ s.sup' hs f + h * Real.log s.card := by
  let m := s.sup' hs f
  let Z := ∑ i ∈ s, Real.exp (f i / h)
  -- Nonemptiness gives a maximizing index. Its weight alone bounds the sum from below.
  have hlow : Real.exp (m/h) ≤ Z := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hs f
    unfold m
    rw [he]
    exact Finset.single_le_sum (f := fun i => Real.exp (f i/h)) (fun _ _ => (Real.exp_pos _).le) hi
  -- Replace each weight by the maximal weight and sum the resulting constant.
  have hhigh : Z ≤ s.card * Real.exp (m/h) := by
    calc
      _ ≤ ∑ _i ∈ s, Real.exp (m/h) := Finset.sum_le_sum fun i hi =>
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Finset.le_sup' f hi) hh.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- The count is positive and the sum contains a positive term, so the logs are legitimate.
  have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) hlow) hh.le
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_log ((Real.exp_pos _).trans_le hlow) hhigh) hh.le
  -- The log of the product separates the count from the largest weight. Rescaling recovers m.
  rw [Real.log_exp, mul_div_cancel₀ _ hh.ne'] at hl
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    mul_div_cancel₀ _ hh.ne', add_comm] at hu
  exact ⟨hl,hu⟩

/-- For fixed scores on a nonempty finite set the smooth maximum tends to the largest score as h
decreases to zero. -/
theorem finite_limit (hs : s.Nonempty) (f : ι → ℝ) :
    Tendsto (fun h => smoothMax h s f) (𝓝[>] 0) (𝓝 (s.sup' hs f)) := by
  -- The number of indices stays fixed, so the entire error term vanishes at zero.
  have hu : Tendsto (fun h : ℝ => s.sup' hs f + h * Real.log s.card) (𝓝[>] 0) (𝓝 (s.sup' hs f)) := by
    have hc : Continuous (fun h : ℝ => s.sup' hs f + h * Real.log s.card) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  -- Apply the squeeze theorem along positive temperatures.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (eventually_mem_nhdsWithin.mono fun _ hh => (finite_bounds hh hs f).1)
    (eventually_mem_nhdsWithin.mono fun _ hh => (finite_bounds hh hs f).2)

end Finite

/-- Mathlib tropicalizes the minimum. Reversing the real order yields max-plus. -/
abbrev MaxPlus := Tropical (WithTop (OrderDual ℝ))

/-- Embed a finite score in the reversed order below the adjoined top. -/
def ofReal (x : ℝ) : MaxPlus := Tropical.trop (↑(OrderDual.toDual x) : WithTop (OrderDual ℝ))

/-- Tropical addition takes the minimum in the reversed order, hence the larger real score. -/
theorem ofReal_add (x y : ℝ) : ofReal x + ofReal y = ofReal (max x y) := by
  unfold ofReal
  rw [← Tropical.trop_min, ← WithTop.coe_min]
  rfl

/-- Tropical multiplication adds scores. Reversing the order leaves ordinary addition intact. -/
theorem ofReal_mul (x y : ℝ) : ofReal x * ofReal y = ofReal (x + y) := by
  unfold ofReal
  rw [← Tropical.trop_add, ← WithTop.coe_add]
  rfl

/-- Max-plus multiplication adds ordinary scores. Adding zero preserves an ordinary score,
so the embedded score zero is the max-plus multiplicative identity. -/
theorem ofReal_zero : ofReal 0 = 1 := rfl

/-- No real score gives the max-plus zero, since that would identify a finite element with the adjoined
top. -/
theorem finite_ne_zero (x : ℝ) : ofReal x ≠ 0 := by
  intro h
  have h' : (↑(OrderDual.toDual x) : WithTop (OrderDual ℝ)) = ⊤ :=
    Tropical.trop_injective h
  exact WithTop.coe_ne_top h'

/-- Every max-plus element, including minus infinity, is unchanged by adding it to itself. The minimum
of two copies is the same element. -/
theorem idempotent (z : MaxPlus) : z+z = z := by
  change Tropical.trop (Tropical.untrop z) + Tropical.trop (Tropical.untrop z) = _
  rw [← Tropical.trop_min, min_self]
  rfl

end GK.Maslov
