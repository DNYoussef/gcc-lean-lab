import CrossMath.Frequency
import GrossmanKatz.Averages

/-!
# Why the FCC exponent tends to two

The local slope is a weighted mean. The large-scale slope runs from the coordinate origin.
A secant from the graph at radius one would instead subtract log 12 in the numerator. The
Maslov limit gives a second proof without statistical fitting.

In log coordinates a sum of positive powers becomes a sum of exponentials before taking the
output log. In `mixture_hasD` the exponents can be any real numbers. Treat the exponent as a
quantity sampled from a finite list, each index weighted by its contribution at the chosen
input. Its mean gives the log slope. This is the finite case of [WainwrightJordan2008],
Proposition 3.1(a), with the log input as parameter.

The positive-radius shell count in [ConwaySloane1997], p. 2374, has exponents zero and two.
Theorem 1 and Proposition 1 of [LitvinovShpiz2004] explain why the larger exponent determines
growth. With the reciprocal of the log radius as scale, `shell_log_growth` applies a two-term
maximum limit to the integer counts. The ratio of the two logs and the local derivative are
different quantities.

References
[WainwrightJordan2008] M. J. Wainwright and M. I. Jordan, Graphical Models, Exponential
Families, and Variational Inference, Foundations and Trends in Machine Learning 1, 2008,
doi:10.1561/2200000001.
[LitvinovShpiz2004] G. L. Litvinov and G. B. Shpiz, The dequantization transform and generalized
Newton polytopes, preprint, 2004, arXiv:math-ph/0412090.
[ConwaySloane1997] J. H. Conway and N. J. A. Sloane, Low-dimensional lattices. VII. Coordination
sequences, Proc. R. Soc. Lond. A 453, 1997, doi:10.1098/rspa.1997.0126.
-/
noncomputable section
namespace CrossMath.Dominance
open GK Real Filter Topology Frequency

variable {ι : Type*} {s : Finset ι}

/-- Write a power as an exponential in log coordinates. Exponentiating the offset makes its
coefficient positive. -/
def term (c p : ℝ) (x : Pos) : ℝ := exp (c + p * log x.val)

/-- A nonempty finite list of positive terms always gives a positive sum. -/
def mixture (hs : s.Nonempty) (c p : ι → ℝ) (x : Pos) : Pos :=
  ⟨∑ i ∈ s, term (c i) (p i) x, Finset.sum_pos (fun _ _ => exp_pos _) hs⟩

/-- The individual contributions, not just their coefficients, weight the exponents. -/
theorem mixture_hasD (hs : s.Nonempty) (c p : ι → ℝ) (a : Pos) :
    HasD geometric geometric (mixture hs c p)
      (geometric (GK.Means.weighted classical s (fun i => term (c i) (p i) a) p)) a := by
  -- Work in the log radius, where each term is an exponential of a linear function plus an
  -- offset.
  let f (i : ι) := fun t : ℝ => exp (c i + p i * t)
  let t := log a.val
  -- Each derivative is the term itself times its exponent.
  have hf (i : ι) (_hi : i ∈ s) : HasDerivAt (f i) (f i t * p i) t := by
    simpa [f] using (((hasDerivAt_id' t).const_mul (p i)).const_add (c i)).exp
  -- Summing the derivatives supplies the numerator of the weighted mean.
  have hd := HasDerivAt.fun_sum hf
  -- Positivity of every term and nonemptiness justify the logarithm rule.
  have hn : 0 < ∑ i ∈ s, f i t := Finset.sum_pos (fun _ _ => exp_pos _) hs
  -- The logarithm divides the derivative by the sum, exactly the normalization of the weights.
  rw [HasD, Equiv.symm_apply_apply]
  unfold GK.coord
  simpa only [geometric_apply, geometric_symm, Real.log_exp, mixture,
    GK.Means.weighted, classical_apply, classical_symm, term, f, t] using hd.log hn.ne'

/-- Encode ten and two by their logarithms to recover the two shell coefficients. -/
def offsets (b : Bool) : ℝ := if b then log 10 else log 2
/-- The two terms carry the quadratic and constant exponents. -/
def powers (b : Bool) : ℝ := if b then 2 else 0

/-- Evaluating the two terms gives ten times the squared radius plus two on the positive domain. -/
theorem shell_as_mixture :
    onPos shell = mixture Finset.univ_nonempty offsets powers := by
  funext a
  -- Equality of positive numbers reduces to equality of their real values.
  apply Subtype.ext
  simp only [mixture, Fintype.sum_bool, term, offsets, powers, onPos, shell]
  -- Expand the exponential of each sum and cancel the logarithms of the positive coefficients.
  simp [exp_add, exp_log (by norm_num : (0:ℝ) < 10), exp_log (by norm_num : (0:ℝ) < 2),
    two_mul, exp_log a.property, sq]

/-- The weighted mean and the shell elasticity describe the same derivative, so decoding gives
equality. -/
theorem shell_weighted (a : Pos) :
    elasticity a.val = GK.Means.weighted classical Finset.univ
      (fun i => term (offsets i) (powers i) a) powers := by
  -- Evaluate the derivative of the same function in its polynomial and sum forms.
  have h := shell_hasD a
  rw [shell_as_mixture] at h
  exact geometric.injective (h.unique (mixture_hasD _ _ _ a))

/-- Above radius one the ratio of logs is a smoothed maximum with positive scale. -/
theorem shell_soft {x : ℝ} (hx : 1 < x) :
    log (shell x).val / log x = Maslov.soft (log x)⁻¹
      (2 + (log x)⁻¹ * log 10) ((log x)⁻¹ * log 2) := by
  -- The positive log radius and its reciprocal are nonzero, so the scale cancels in each
  -- exponent.
  have hn := (log_pos hx).ne'
  have hp : 0 < x := zero_lt_one.trans hx
  rw [Maslov.soft, add_div, mul_div_cancel_left₀ _ (inv_ne_zero hn),
    mul_div_cancel_left₀ _ (inv_ne_zero hn), div_inv_eq_mul, exp_add,
    exp_log (by norm_num : (0:ℝ)<10), exp_log (by norm_num : (0:ℝ)<2),
    two_mul, exp_add, exp_log hp, div_eq_inv_mul]
  -- Expand the square and commute the factors to recover ten times the squared radius.
  simp only [shell, sq, mul_comm]

/-- A direct use of the tropical limit on the integer sequence itself. -/
theorem shell_log_growth :
    Tendsto (fun n : ℕ => log (count n) / log n) atTop (𝓝 2) := by
  -- First let a real scale approach zero from the positive side.
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  -- Both scaled offsets vanish, leaving the maximum of two and zero.
  have h := Maslov.limit_moving ((tendsto_const_nhds (x := (2:ℝ))).add
    (ht.mul_const (log 10))) (ht.mul_const (log 2))
  rw [zero_mul, add_zero, zero_mul, max_eq_left (by norm_num : (0:ℝ) ≤ 2)] at h
  -- Along the integers the log radius grows without bound, so its reciprocal has this limit.
  have hm : Tendsto (fun n : ℕ => (log n)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  -- Eventually the radius exceeds one. This avoids both the exceptional center and a zero
  -- denominator.
  refine (h.comp hm).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [count, ← shell_lattice (zero_lt_one.trans hn), shell_soft (by exact_mod_cast hn)]
  rfl

end CrossMath.Dominance
