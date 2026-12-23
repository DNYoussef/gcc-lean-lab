import CrossMath.Endpoints
import CrossMath.Leading

/-!
# Sensitivity near the singular member of the frame family

The convention for rate is half the time derivative of squared distance.
The interval x < 1 continues the bar framework. The separation theorem
in Motion covers x from one through the square root of five. None of the
proofs here uses that theorem.

Can a rigid frame have tiny rates on every bar while another distance changes
appreciably? In `no_uniform` the frame parameter is positive and at most one.
A single velocity field gives zero on the 24 original bars and minus x on the
six braces. The rate on the missing pair stays at least three quarters.
At zero this becomes a nontrivial flex of Jessen's orthogonal icosahedron.

Compare [Goldberg1980, p. 37, (1)-(2)] with his a equal to two and his apex
coordinate equal to one plus our x. His edge equation then has discriminant
term four times x squared. See also [Izmestiev2011, p. 588]. The present
comparison uses a named pair as reference. Singular values in
[HolmesCerfonEtAl2020, Corollary 3.4] use a norm and remove trivial motions.
Below one we use only the bar equations.

At a positive integer frequency `signal` adds a unit baseline to one copy
of the mean squared brace rate per shell site [TeoSloane1985, Table VII].
Along the log-frequency path the multiplier is the polynomial extension
of that count to real frequencies. This is a modeling choice. On a log scale
`expansion` gives three exponentials. The logarithmic derivative of their sum
increases strictly with t,
as expected from [MichalekEtAl2015, Theorem 2.2] with reversed parameter sign.
At b equal to one two terms share the highest power and their coefficients
sum to eleven. Compare the diagonal case of [WeisKnauf2012, Lemma 9].

References
[Goldberg1980] M. Goldberg, The Stability of Buckled Icosahedral Structures, Structural Topology
5, 1980.
[Izmestiev2011] I. Izmestiev, Examples of infinitesimally flexible 3-dimensional hyperbolic
cone-manifolds, J. Math. Soc. Japan 63, 2011, doi:10.2969/jmsj/06320581.
[HolmesCerfonEtAl2020] M. Holmes-Cerfon, L. Theran and S. J. Gortler, Almost-rigidity of
frameworks, preprint v2, 2020, arXiv:1908.03802.
[TeoSloane1985] B. K. Teo and N. J. A. Sloane, Magic Numbers in Polygonal and Polyhedral
Clusters, Inorganic Chemistry 24, 4545-4558, 1985, doi:10.1021/ic00220a025.
[MichalekEtAl2015] M. Michalek, B. Sturmfels, C. Uhler and P. Zwiernik, Exponential Varieties,
preprint v2, 2015, arXiv:1412.6185.
[WeisKnauf2012] S. Weis and A. Knauf, Entropy Distance: New Quantum Phenomena, Journal of
Mathematical Physics 53, 102206, 2012, doi:10.1063/1.4757652.
-/
noncomputable section
namespace Observations.Weak
open CrossMath CrossMath.Rigidity CrossMath.Struts Filter Topology Real

/-- A polynomial velocity, scaled so each brace has rate -x. -/
def probe (x : ℝ) : Sites 12 3 :=
  ![![0, (-2*x/16), ((3-x)/16)],
    ![0, (-2*x/16), (-(3-x)/16)],
    ![0, (2*x/16), ((3-x)/16)],
    ![0, (2*x/16), (-(3-x)/16)],
    ![(-2*x/16), ((3-x)/16), 0],
    ![(-2*x/16), (-(3-x)/16), 0],
    ![(2*x/16), ((3-x)/16), 0],
    ![(2*x/16), (-(3-x)/16), 0],
    ![((3-x)/16), 0, (-2*x/16)],
    ![((3-x)/16), 0, (2*x/16)],
    ![(-(3-x)/16), 0, (-2*x/16)],
    ![(-(3-x)/16), 0, (2*x/16)]]

set_option maxHeartbeats 5000000 in
/-- Test all thirty bars. Only the six brace rates depend on the frame parameter. -/
theorem rates (x : ℝ) (k : Fin 30) :
    rate (frame x) (probe x) (bars k).1 (bars k).2 = if k.val < 24 then 0 else -x := by
  rw [rate, Fin.sum_univ_three]
  fin_cases k
  · change (0 - 2)*(0 - (-2*x/16)) + (2 - (x+1))*((-2*x/16) - ((3-x)/16)) + ((x+1) - 0)*(((3-x)/16) - 0) = 0
    ring
  · change (0 - 2)*(0 - (-2*x/16)) + (2 - (x+1))*((-2*x/16) - ((3-x)/16)) + ((-(x+1)) - 0)*((-(3-x)/16) - 0) = 0
    ring
  · change (0 - 2)*(0 - (-2*x/16)) + ((-2) - (-(x+1)))*((2*x/16) - (-(3-x)/16)) + ((x+1) - 0)*(((3-x)/16) - 0) = 0
    ring
  · change (0 - 2)*(0 - (-2*x/16)) + ((-2) - (-(x+1)))*((2*x/16) - (-(3-x)/16)) + ((-(x+1)) - 0)*((-(3-x)/16) - 0) = 0
    ring
  · change (0 - (-2))*(0 - (2*x/16)) + (2 - (x+1))*((-2*x/16) - ((3-x)/16)) + ((x+1) - 0)*(((3-x)/16) - 0) = 0
    ring
  · change (0 - (-2))*(0 - (2*x/16)) + (2 - (x+1))*((-2*x/16) - ((3-x)/16)) + ((-(x+1)) - 0)*((-(3-x)/16) - 0) = 0
    ring
  · change (0 - (-2))*(0 - (2*x/16)) + ((-2) - (-(x+1)))*((2*x/16) - (-(3-x)/16)) + ((x+1) - 0)*(((3-x)/16) - 0) = 0
    ring
  · change (0 - (-2))*(0 - (2*x/16)) + ((-2) - (-(x+1)))*((2*x/16) - (-(3-x)/16)) + ((-(x+1)) - 0)*((-(3-x)/16) - 0) = 0
    ring
  · change (2 - (x+1))*((-2*x/16) - ((3-x)/16)) + ((x+1) - 0)*(((3-x)/16) - 0) + (0 - 2)*(0 - (-2*x/16)) = 0
    ring
  · change (2 - (x+1))*((-2*x/16) - ((3-x)/16)) + ((x+1) - 0)*(((3-x)/16) - 0) + (0 - (-2))*(0 - (2*x/16)) = 0
    ring
  · change (2 - (x+1))*((-2*x/16) - ((3-x)/16)) + ((-(x+1)) - 0)*((-(3-x)/16) - 0) + (0 - 2)*(0 - (-2*x/16)) = 0
    ring
  · change (2 - (x+1))*((-2*x/16) - ((3-x)/16)) + ((-(x+1)) - 0)*((-(3-x)/16) - 0) + (0 - (-2))*(0 - (2*x/16)) = 0
    ring
  · change ((-2) - (-(x+1)))*((2*x/16) - (-(3-x)/16)) + ((x+1) - 0)*(((3-x)/16) - 0) + (0 - 2)*(0 - (-2*x/16)) = 0
    ring
  · change ((-2) - (-(x+1)))*((2*x/16) - (-(3-x)/16)) + ((x+1) - 0)*(((3-x)/16) - 0) + (0 - (-2))*(0 - (2*x/16)) = 0
    ring
  · change ((-2) - (-(x+1)))*((2*x/16) - (-(3-x)/16)) + ((-(x+1)) - 0)*((-(3-x)/16) - 0) + (0 - 2)*(0 - (-2*x/16)) = 0
    ring
  · change ((-2) - (-(x+1)))*((2*x/16) - (-(3-x)/16)) + ((-(x+1)) - 0)*((-(3-x)/16) - 0) + (0 - (-2))*(0 - (2*x/16)) = 0
    ring
  · change (0 - (x+1))*(0 - ((3-x)/16)) + (2 - 0)*((-2*x/16) - 0) + ((x+1) - 2)*(((3-x)/16) - (-2*x/16)) = 0
    ring
  · change (0 - (x+1))*(0 - ((3-x)/16)) + (2 - 0)*((-2*x/16) - 0) + ((-(x+1)) - (-2))*((-(3-x)/16) - (2*x/16)) = 0
    ring
  · change (0 - (x+1))*(0 - ((3-x)/16)) + ((-2) - 0)*((2*x/16) - 0) + ((x+1) - 2)*(((3-x)/16) - (-2*x/16)) = 0
    ring
  · change (0 - (x+1))*(0 - ((3-x)/16)) + ((-2) - 0)*((2*x/16) - 0) + ((-(x+1)) - (-2))*((-(3-x)/16) - (2*x/16)) = 0
    ring
  · change (0 - (-(x+1)))*(0 - (-(3-x)/16)) + (2 - 0)*((-2*x/16) - 0) + ((x+1) - 2)*(((3-x)/16) - (-2*x/16)) = 0
    ring
  · change (0 - (-(x+1)))*(0 - (-(3-x)/16)) + (2 - 0)*((-2*x/16) - 0) + ((-(x+1)) - (-2))*((-(3-x)/16) - (2*x/16)) = 0
    ring
  · change (0 - (-(x+1)))*(0 - (-(3-x)/16)) + ((-2) - 0)*((2*x/16) - 0) + ((x+1) - 2)*(((3-x)/16) - (-2*x/16)) = 0
    ring
  · change (0 - (-(x+1)))*(0 - (-(3-x)/16)) + ((-2) - 0)*((2*x/16) - 0) + ((-(x+1)) - (-2))*((-(3-x)/16) - (2*x/16)) = 0
    ring
  · change (0 - 0)*(0 - 0) + (2 - (-2))*((-2*x/16) - (2*x/16)) + ((x+1) - (x+1))*(((3-x)/16) - ((3-x)/16)) = -x
    ring
  · change (0 - 0)*(0 - 0) + (2 - (-2))*((-2*x/16) - (2*x/16)) + ((-(x+1)) - (-(x+1)))*((-(3-x)/16) - (-(3-x)/16)) = -x
    ring
  · change (2 - (-2))*((-2*x/16) - (2*x/16)) + ((x+1) - (x+1))*(((3-x)/16) - ((3-x)/16)) + (0 - 0)*(0 - 0) = -x
    ring
  · change (2 - (-2))*((-2*x/16) - (2*x/16)) + ((-(x+1)) - (-(x+1)))*((-(3-x)/16) - (-(3-x)/16)) + (0 - 0)*(0 - 0) = -x
    ring
  · change ((x+1) - (x+1))*(((3-x)/16) - ((3-x)/16)) + (0 - 0)*(0 - 0) + (2 - (-2))*((-2*x/16) - (2*x/16)) = -x
    ring
  · change ((-(x+1)) - (-(x+1)))*((-(3-x)/16) - (-(3-x)/16)) + (0 - 0)*(0 - 0) + (2 - (-2))*((-2*x/16) - (2*x/16)) = -x
    ring

/-- Evaluate the same velocity on the unlisted pair of joints zero and one. -/
theorem reference (x : ℝ) :
    rate (frame x) (probe x) 0 1 = (x+1)*(3-x)/4 := by
  rw [rate, Fin.sum_univ_three]
  change (0 - 0)*(0 - 0) + (2 - 2)*((-2*x/16) - (-2*x/16)) + ((x+1) - (-(x+1)))*(((3-x)/16) - (-(3-x)/16)) = _
  ring

/-- At zero every bar rate vanishes while a nonbar changes, ruling out a pure rigid motion. -/
theorem singular : ¬ SpaceRigid (frame 0) bars := by
  intro h
  have hv : probe 0 ∈ LinearMap.ker (rigidity (frame 0) bars) := by
    rw [flex_iff]
    intro k
    simp [rates]
  -- A rigid velocity would preserve the missing pair as well.
  have hw := spaceMotion_flex (frame 0) (fun _ : Fin 1 => (0,1)) (h hv)
  rw [flex_iff] at hw
  have he : rate (frame 0) (probe 0) 0 1 = 0 := hw 0
  norm_num [reference] at he

/-- Average the squares of the six brace rates under the chosen velocity. -/
def braceMean (x : ℝ) :=
    (∑ j : Fin 6, (rigidity (frame x) bars (probe x) (Fin.natAdd 24 j))^2) / 6

/-- Identical rates on all braces give a mean square of x squared. -/
theorem mean_eq (x : ℝ) : braceMean x = x^2 := by
  have he (j : Fin 6) : rigidity (frame x) bars (probe x) (Fin.natAdd 24 j) = -x := by
    apply (rates x (Fin.natAdd 24 j)).trans
    rw [if_neg (by simp)]
  simp [braceMean, he]

/-- Rate on a nonbar is bounded below. Thus arbitrarily small responses
are not merely caused by shrinking all velocities. -/
theorem no_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ SpaceRigid (frame x) bars ∧
      3/4 ≤ rate (frame x) (probe x) 0 1 ∧
      ∀ k : Fin 30, |rigidity (frame x) bars (probe x) k| < ε := by
  -- Choosing a positive parameter below the tolerance controls every brace while retaining
  -- rigidity.
  let x := min 1 (ε/2)
  have h : 0 < x := lt_min zero_lt_one (half_pos he)
  have hx : x ≤ 1 := min_le_left _ _
  refine ⟨x, h, hx, rigid h, ?_, ?_⟩
  · rw [reference]
    nlinarith
  · intro k
    change |rate (frame x) (probe x) (bars k).1 (bars k).2| < ε
    rw [rates]
    split
    · simpa using he
    · rw [abs_neg, abs_of_pos h]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self he)

/-- Add a unit baseline to the brace mean weighted by the shell polynomial.
At a positive integer frequency this counts one copy per shell site.
The model makes no independence assumption. -/
def signal (F x : ℝ) := 1 + (Frequency.shell F).val * braceMean x

/-- At a positive integer frequency the factor multiplying the mean equals the lattice shell
count. -/
theorem lattice {n : ℕ} (hn : 0 < n) (x : ℝ) :
    signal n x = 1 + Frequency.count n * x^2 := by
  rw [signal, Frequency.shell_lattice hn, mean_eq]
  rfl

/-- Logarithms of the three positive coefficients one, ten and two. -/
def coeff : Fin 3 → ℝ := ![0, log 10, log 2]
/-- Growth rates after setting frequency to exp t and displacement parameter to exp of minus b
times t. -/
def powers (b : ℝ) : Fin 3 → ℝ := ![0,2-2*b,-2*b]
/-- The largest rate comes from either the baseline or the quadratic frequency term. -/
def peak (b : ℝ) := max 0 (2-2*b)

/-- Expand the chosen response as a sum of three exponentials in log frequency. -/
theorem expansion (b t : ℝ) :
    signal (exp t) (exp (-b*t)) = Response.total Finset.univ coeff (powers b) t := by
  rw [signal, mean_eq, Response.total, Fin.sum_univ_three]
  change 1 + (10 * exp t ^ 2 + 2) * exp (-b*t)^2 =
    exp (0+0*t) + exp (log 10+(2-2*b)*t) + exp (log 2+(-2*b)*t)
  rw [zero_mul, zero_add, exp_zero, exp_add, exp_add, exp_log (by norm_num : (0:ℝ)<10),
    exp_log (by norm_num : (0:ℝ)<2), show (2-2*b)*t = (t+t)+(-b*t + -b*t) by ring,
    show -2*b*t = -b*t + -b*t by ring]
  simp only [exp_add]
  ring

/-- The last rate is always two below the middle one. -/
theorem top (b : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (powers b) = peak b := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
    · exact le_trans (show -2*b ≤ 2-2*b by linarith) (le_max_right _ _)
  · exact max_le (Finset.le_sup' (powers b) (Finset.mem_univ 0))
      (Finset.le_sup' (powers b) (Finset.mem_univ 1))

/-- Mean of the three rates weighted by their contributions to the signal. -/
def elasticity (b : ℝ) := Response.slope Finset.univ coeff (powers b)

/-- Ordinary derivative of the logarithm along log frequency. -/
theorem actual_derivative (b t : ℝ) :
    HasDerivAt (fun z => log (signal (exp z) (exp (-b*z)))) (elasticity b t) t := by
  simp_rw [expansion]
  exact (Response.total_deriv coeff (powers b) Finset.univ t).log
    (Response.total_pos _ _ Finset.univ_nonempty _).ne'

/-- The last two rates differ for every b, so the logarithmic slope increases strictly. -/
theorem strict (b : ℝ) : StrictMono (elasticity b) := by
  apply Response.strict _ _ Finset.univ_nonempty (Finset.mem_univ 1) (Finset.mem_univ 2)
  change 2-2*b ≠ -2*b
  linarith

/-- The soft maximum at small positive scale and the large-parameter slope tend to the same
peak. -/
theorem limits (b : ℝ) :
    Tendsto (Maslov.finiteSoft Finset.univ (powers b)) (𝓝[>] 0) (𝓝 (peak b)) ∧
    Tendsto (elasticity b) atTop (𝓝 (peak b)) := by
  rw [← top]
  exact ⟨Maslov.finite_limit _ _, Leading.exponent_limit _ _ _⟩

/-- At b equal to one the baseline and the term of weight ten both survive. -/
theorem critical :
    Tendsto (fun t => signal (exp t) (exp (-1*t))) atTop (𝓝 11) := by
  have he : Finset.univ.sup' Finset.univ_nonempty (powers 1) = 0 := by
    rw [top, peak]
    norm_num
  -- The tie at rate zero retains two coefficients. The third term has rate minus two.
  have hl : Leading.leaders Finset.univ_nonempty (powers 1) = {0,1} := by
    ext i
    rw [Leading.leaders, he]
    fin_cases i <;> norm_num [powers, Matrix.cons_val_two]
  have h := Leading.normalized coeff (powers 1) Finset.univ_nonempty
  rw [Leading.coeff, hl, he, Finset.sum_pair (by decide : (0:Fin 3) ≠ 1)] at h
  simp only [zero_mul, exp_zero, div_one, show coeff 0 = 0 by rfl, show coeff 1 = log 10 by rfl,
    exp_log (by norm_num : (0:ℝ)<10)] at h
  norm_num at h
  simp_rw [expansion]
  exact h

/-- For b above one both variable terms decay and the unit baseline remains. -/
theorem to_baseline {b : ℝ} (hb : 1 < b) :
    Tendsto (fun t => signal (exp t) (exp (-b*t))) atTop (𝓝 1) := by
  have he : Finset.univ.sup' Finset.univ_nonempty (powers b) = 0 := by
    rw [top, peak, max_eq_left (by linarith : 2-2*b ≤ 0)]
  have hl : Leading.leaders Finset.univ_nonempty (powers b) = {0} := by
    ext i
    rw [Leading.leaders, he]
    fin_cases i <;> norm_num [powers, Matrix.cons_val_two] <;> linarith
  have h := Leading.normalized coeff (powers b) Finset.univ_nonempty
  rw [Leading.coeff, hl, he, Finset.sum_singleton] at h
  simp only [zero_mul, exp_zero, div_one, show coeff 0 = 0 by rfl] at h
  simp_rw [expansion]
  exact h

/-- For b below one the term with coefficient ten grows without bound. -/
theorem growing {b : ℝ} (hb : b < 1) :
    Tendsto (fun t => signal (exp t) (exp (-b*t))) atTop atTop := by
  have hv := (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop
    (show 0 < 2-2*b by linarith)
  have h : Tendsto (fun t => exp (log 10+(2-2*b)*t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_atTop_mono (fun t => le_add_of_nonneg_left
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10))) hv)
  apply tendsto_atTop_mono _ h
  intro t
  rw [expansion,Response.total,Fin.sum_univ_three]
  exact le_trans (le_add_of_nonneg_left (exp_pos _).le) (le_add_of_nonneg_right (exp_pos _).le)

end Observations.Weak
