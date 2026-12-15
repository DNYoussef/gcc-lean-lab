import CrossMath.Endpoints
import CrossMath.Leading

/-!
# A rank-weighted sum over the 64 possible bracings

The first 24 rows are mandatory. Every other row can be selected
independently. The rank in the weight is computed on this placement.
-/
noncomputable section
namespace Observations.Brace
open CrossMath CrossMath.Rigidity CrossMath.Struts LinearMap Module Filter Topology Real

abbrev Choice := Finset (Fin 6)

def selected (p : Sites 12 3) (S : Choice) :
    Sites 12 3 →ₗ[ℝ] ((Fin 24 → ℝ) × (↥S → ℝ)) where
  toFun u := (rigidity p unbraced u, fun b => rigidity p bars u (Fin.natAdd 24 b.val))
  map_add' u v := by simp [map_add]; rfl
  map_smul' c u := by simp [map_smul]; rfl

def countRank (p : Sites 12 3) (S : Choice) : ℝ :=
  finrank ℝ (range (selected p S))

theorem subrank {p : Sites 12 3} (hs : Function.Surjective (rigidity p bars))
    (S : Choice) : countRank p S = 24 + S.card := by
  have hc : Function.Surjective (selected p S) := by
    rintro ⟨f,g⟩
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

theorem rank (hx : 0 < x) (S : Choice) : countRank (frame x) S = 24 + S.card := by
  apply subrank _ S
  apply range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pi, Fintype.card_fin, (full_rank hx).1]

def score (x a : ℝ) (S : Choice) : ℝ := countRank (frame x) S - a*S.card
def envelope (a : ℝ) := 24 + 6 * max 0 (1-a)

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

theorem two_limits (hx : 0 < x) (a : ℝ) (c : Choice → ℝ) :
    Tendsto (Maslov.finiteSoft Finset.univ (score x a)) (𝓝[>] 0) (𝓝 (envelope a)) ∧
    Tendsto (Response.slope Finset.univ c (score x a)) atTop (𝓝 (envelope a)) := by
  rw [← top hx a]
  exact ⟨Maslov.finite_limit _ _, Leading.exponent_limit _ _ _⟩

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

/-- c stores an independent log bias per brace. -/
def bias (u : ℝ) (S : Choice) : ℝ := u*S.card

theorem factor (hx : 0 < x) (a u t : ℝ) :
    Response.total Finset.univ (bias u) (score x a) t =
      exp (24*t) * (1 + exp (u+(1-a)*t))^6 := by
  have hu : (Finset.univ : Choice).powerset = Finset.univ := by ext; simp
  have hf := Finset.prod_one_add (f := fun _ : Fin 6 => exp (u+(1-a)*t)) Finset.univ
  rw [hu] at hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hf
  rw [hf,Finset.mul_sum,Response.total]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Response.w, bias, score, rank hx, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem exact_slope (hx : 0 < x) (a u t : ℝ) :
    Response.slope Finset.univ (bias u) (score x a) t =
      24 + 6*(1-a)*exp (u+(1-a)*t)/(1+exp (u+(1-a)*t)) := by
  have ht := Response.total_deriv (bias u) (score x a) Finset.univ t
  rw [show Response.total Finset.univ (bias u) (score x a) =
      (fun z => exp (24*z)*(1+exp (u+(1-a)*z))^6) from funext (factor hx a u)] at ht
  have h := ((hasDerivAt_id' t).const_mul 24).exp.mul
    (((((hasDerivAt_id' t).const_mul (1-a)).const_add u).exp.const_add 1).pow 6)
  simp only [Pi.pow_apply] at h
  rw [Response.slope, ht.unique h, factor hx]
  have hp : 0 < 1 + exp (u+(1-a)*t) := by positivity
  field_simp <;> ring

/-- At the same weights, moving the penalty and holding it fixed give
different derivatives. The first derivative follows the charge u = -t. -/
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
