import CrossMath.Endpoints
import CrossMath.Leading

/-!
# A rank-weighted sum over the 64 possible bracings

The first 24 rows are mandatory. Every other row can be selected
independently. The rank in the weight is computed on this placement.

Which braces pay for themselves? At a positive frame parameter all 30 bar rows are independent,
the isostatic case of [Whiteley2004, Theorem 60.1.2]. Thus `rank` gives one rank unit per added
brace. At cost one all 64 choices tie. Above that cost the empty choice wins. Below it the full
choice wins.

The maximum estimate in [BlanchardEtAl2019, (4.2)] controls soft maximization. The common bias u
contributes once per selected brace. After removing the baseline, `factor` expands six
independent binary choices by Finset.prod_one_add [Holzl2017]. This is also the subset product
in [Sokal2005, Example 2.1] at q equal to one. The tree example illustrates the algebra only.

Proposition 3.1 of [WainwrightJordan2008] identifies the log derivative with a mean score. In
`same_weights` the score with unit cost stays 24. Its weights agree along the entire path with
the cost-free weights at moving bias minus t. Freezing that bias at the evaluation point before
differentiating the cost-free family gives 27, since a uniform choice contains three braces on
average.

Finally `shell_limit` uses the real polynomial for the positive-distance FCC counts
[ConwaySloane1997, p. 2374]. Its limiting logarithmic slope doubles the limiting score.

References
[Whiteley2004] W. Whiteley, Rigidity and Scene Analysis, Handbook of Discrete and Computational
Geometry, 2nd ed., Ch. 60, CRC Press, 2004, isbn:1584883014.
[Holzl2017] J. Holzl and Mathlib contributors, Mathlib.Algebra.BigOperators.Ring.Finset, Lean
Mathlib, file copyright, 2017.
[Sokal2005] A. D. Sokal, The multivariate Tutte polynomial (alias Potts model) for graphs and
matroids, preprint, 2005, arXiv:math/0503607.
[WainwrightJordan2008] M. J. Wainwright and M. I. Jordan, Graphical Models, Exponential
Families, and Variational Inference, Foundations and Trends in Machine Learning 1, 2008,
doi:10.1561/2200000001.
[BlanchardEtAl2019] P. Blanchard, D. J. Higham and N. J. Higham, Accurate Computation of the
Log-Sum-Exp and Softmax Functions, preprint v1, 2019, arXiv:1909.03469.
[ConwaySloane1997] J. H. Conway and N. J. A. Sloane, Low-dimensional lattices. VII. Coordination
sequences, Proc. R. Soc. Lond. A 453, 1997, doi:10.1098/rspa.1997.0126.
-/
noncomputable section
namespace Observations.Brace
open CrossMath CrossMath.Rigidity CrossMath.Struts LinearMap Module Filter Topology Real

/-- A subset of the six optional bars. -/
abbrev Choice := Finset (Fin 6)

/-- Read the first 24 rates and the optional rates indexed by the chosen subset. -/
def selected (p : Sites 12 3) (S : Choice) :
    Sites 12 3 →ₗ[ℝ] ((Fin 24 → ℝ) × (↥S → ℝ)) where
  toFun u := (rigidity p unbraced u, fun b => rigidity p bars u (Fin.natAdd 24 b.val))
  map_add' u v := by simp [map_add]; rfl
  map_smul' c u := by simp [map_smul]; rfl

/-- Dimension of the selected rate space, expressed as a real number. -/
def countRank (p : Sites 12 3) (S : Choice) : ℝ :=
  finrank ℝ (range (selected p S))

/-- Surjectivity for all bars makes each retained row contribute one dimension. -/
theorem subrank {p : Sites 12 3} (hs : Function.Surjective (rigidity p bars))
    (S : Choice) : countRank p S = 24 + S.card := by
  have hc : Function.Surjective (selected p S) := by
    rintro ⟨f,g⟩
    -- Fill missing brace rates with zero to obtain one request for the surjective map.
    let extg := fun i : Fin 6 => if hi : i ∈ S then g ⟨i,hi⟩ else 0
    obtain ⟨u,hu⟩ := hs (Fin.append f extg)
    refine ⟨u, Prod.ext ?_ ?_⟩
    · funext b
      have he := congrFun hu (Fin.castAdd 6 b)
      rw [Fin.append_left] at he
      exact he
    · funext b
      have he := congrFun hu (Fin.natAdd 24 b.val)
      rw [Fin.append_right] at he
      change rigidity p bars u (Fin.natAdd 24 b.val) = g b
      simpa [extg,b.property] using he
  rw [countRank, range_eq_top.mpr hc, finrank_top, finrank_prod, finrank_pi, finrank_pi]
  simp

variable {x : ℝ}

/-- Every chosen brace contributes one rank unit for a positive frame parameter. -/
theorem rank (hx : 0 < x) (S : Choice) : countRank (frame x) S = 24 + S.card := by
  apply subrank _ S
  apply range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi, Fintype.card_fin, (full_rank hx).1]

/-- Subtract a fixed cost for every chosen brace from the rank. -/
def score (x a : ℝ) (S : Choice) : ℝ := countRank (frame x) S - a*S.card
/-- Best score obtained by keeping every positive gain. -/
def envelope (a : ℝ) := 24 + 6 * max 0 (1-a)

/-- All choices have score at most the envelope and either the empty or full choice attains it. -/
theorem top (hx : 0 < x) (a : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (score x a) = envelope a := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro S _
    have h : (S.card : ℝ) ≤ 6 := by
      exact_mod_cast (show S.card ≤ 6 by simpa using Finset.card_le_univ S)
    rw [score, rank hx, envelope]
    rcases le_total 1 a with h1 | h1
    · rw [max_eq_left (by linarith : 1-a ≤ 0)]
      nlinarith [(show (0:ℝ) ≤ S.card by positivity)]
    · rw [max_eq_right (by linarith : 0 ≤ 1-a)]
      nlinarith
  · rcases le_total 1 a with h1 | h1
    · apply le_trans _ (Finset.le_sup' (score x a) (Finset.mem_univ ∅))
      rw [envelope, max_eq_left (by linarith : 1-a ≤ 0), score, rank hx]
      simp
    · apply le_trans _ (Finset.le_sup' (score x a) (Finset.mem_univ Finset.univ))
      rw [envelope, max_eq_right (by linarith : 0 ≤ 1-a), score, rank hx]
      simp
      linarith

/-- Soft maximization at vanishing positive scale and mean score at large parameter approach the
same envelope. The mean allows arbitrary fixed offsets. -/
theorem two_limits (hx : 0 < x) (a : ℝ) (c : Choice → ℝ) :
    Tendsto (Maslov.finiteSoft Finset.univ (score x a)) (𝓝[>] 0) (𝓝 (envelope a)) ∧
    Tendsto (Response.slope Finset.univ c (score x a)) atTop (𝓝 (envelope a)) := by
  rw [← top hx a]
  exact ⟨Maslov.finite_limit _ _, Leading.exponent_limit _ _ _⟩

/-- At unit cost all 64 scores are 24, so the first soft maximum correction has coefficient log
64. -/
theorem multiplicity (hx : 0 < x) :
    Tendsto (fun h => (Maslov.finiteSoft Finset.univ (score x 1) h - 24)/h)
      (𝓝[>] 0) (𝓝 (log 64)) := by
  have he : Finset.univ.sup' Finset.univ_nonempty (score x 1) = 24 := by
    rw [top hx, envelope]
    norm_num
  have hl : Leading.leaders Finset.univ_nonempty (score x 1) = Finset.univ := by
    ext S
    simp [Leading.leaders, he, score, rank hx]
  have h := Leading.maslov_ties (score x 1) Finset.univ_nonempty
  rw [hl,he] at h
  norm_num [Choice, Fintype.card_finset] at h
  exact h

/-- Total log bias of a choice. Each selected brace contributes the same amount u. -/
def bias (u : ℝ) (S : Choice) : ℝ := u*S.card

/-- A common bias per chosen brace turns the weighted sum into a sixth power times the mandatory
contribution. -/
theorem factor (hx : 0 < x) (a u t : ℝ) :
    Response.total Finset.univ (bias u) (score x a) t =
      exp (24*t) * (1 + exp (u+(1-a)*t))^6 := by
  have hu : (Finset.univ : Choice).powerset = Finset.univ := by ext; simp
  -- Each factor contributes either one or the weight of including this brace.
  have hf := Finset.prod_one_add (f := fun _ : Fin 6 => exp (u+(1-a)*t)) Finset.univ
  rw [hu] at hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hf
  rw [hf,Finset.mul_sum,Response.total]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Response.w, bias, score, rank hx, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- Holding the cost and bias fixed gives a logistic weight for each optional gain. -/
theorem exact_slope (hx : 0 < x) (a u t : ℝ) :
    Response.slope Finset.univ (bias u) (score x a) t =
      24 + 6*(1-a)*exp (u+(1-a)*t)/(1+exp (u+(1-a)*t)) := by
  have ht := Response.total_deriv (bias u) (score x a) Finset.univ t
  rw [show Response.total Finset.univ (bias u) (score x a) =
      (fun z => exp (24*z)*(1+exp (u+(1-a)*z))^6) from funext (factor hx a u)] at ht
  -- Differentiate the product while holding the bias fixed.
  have h := ((hasDerivAt_id' t).const_mul 24).exp.mul
    (((((hasDerivAt_id' t).const_mul (1-a)).const_add u).exp.const_add 1).pow 6)
  simp only [Pi.pow_apply] at h
  rw [Response.slope, ht.unique h, factor hx]
  have hp : 0 < 1 + exp (u+(1-a)*t) := by positivity
  field_simp <;> ring

/-- The unit-cost family at bias zero has slope 24. Its weights agree for every z
with the cost-free family at moving bias -z, so their log totals have the same
derivative. Holding the cost-free bias fixed at -t while varying z instead gives
derivative 27 at z = t. -/
theorem same_weights (hx : 0 < x) (t : ℝ) :
    (∀ S : Choice, Response.w (bias 0) (score x 1) t S =
      Response.w (bias (-t)) (score x 0) t S) ∧
    Response.slope Finset.univ (bias 0) (score x 1) t = 24 ∧
    Response.slope Finset.univ (bias (-t)) (score x 0) t = 27 ∧
    Response.variance Finset.univ (bias 0) (score x 1) t = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    unfold Response.w bias score
    congr 1
    ring
  · simp [exact_slope hx]
  · norm_num [exact_slope hx]
  · apply (Response.zero_iff _ _ Finset.univ_nonempty _).mpr
    intro S _
    rw [exact_slope hx, score, rank hx]
    ring

/-- Evaluating the response on the logarithm of the shell size and multiplying by its elasticity
doubles the limiting score. -/
theorem shell_limit (hx : 0 < x) (a : ℝ) (c : Choice → ℝ) :
    Tendsto (fun F => Frequency.elasticity F *
      Response.slope Finset.univ c (score x a) (log (Frequency.shell F).val))
      atTop (𝓝 (2 * envelope a)) := by
  have h : Tendsto (fun z : ℝ => (Frequency.shell z).val) atTop atTop := by
    refine tendsto_atTop_mono (f := fun z : ℝ => 10*z^2)
      (fun z => by exact le_add_of_nonneg_right (by norm_num)) ?_
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num)
  exact Frequency.elasticity_limit.mul ((two_limits hx a c).2.comp (tendsto_log_atTop.comp h))

end Observations.Brace
