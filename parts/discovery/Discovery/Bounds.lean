import Discovery.Scalar

/-! Finite-contrast inequalities for the converse. These give actual positive
witnesses. No asymptotic Taylor expansion is assumed. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

/-- Lower entropy bound with the correct local quadratic coefficient. -/
theorem phi_lower {x B : ℝ} (hp : 0 < x) (hb : x ≤ B) (hb' : 1 ≤ B) :
    (x-1)^2 ≤ 2*B*(phi x - (x-1)) := by
  let F (r : ℝ) := 2*B*(phi r - (r-1)) - (r-1)^2
  have hd (r : ℝ) (hr : 0 < r) :
      HasDerivAt F (2*(B*log r - (r-1))) r := by
    have i := hasDerivAt_id' r
    apply ((((dphi i hr).sub (i.sub_const 1)).const_mul (2*B)).sub
      ((i.sub_const 1).fun_pow 2)).congr_deriv
    ring
  have z : F 1 = 0 := by simp [F,phi]
  suffices key : F 1 ≤ F x by rw [z] at key; exact sub_nonneg.mp key
  rcases le_total x 1 with hx|hx
  · have mono : AntitoneOn F (Set.Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun r hr => (hd r (hp.trans_le hr.1)).continuousAt.continuousWithinAt
      · exact fun r hr => (hd r (hp.trans_le (interior_subset hr).1)).differentiableAt.differentiableWithinAt
      intro r hr
      obtain ⟨lo,hi⟩ := Set.mem_Icc.mp (interior_subset hr)
      have h := hp.trans_le lo
      rw [(hd r h).deriv]
      have p := mul_le_mul_of_nonpos_right hb' (Real.log_nonpos h.le hi)
      linarith [Real.log_le_sub_one_of_pos h]
    exact mono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  · have mono : MonotoneOn F (Set.Icc 1 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun r hr => (hd r (one_pos.trans_le hr.1)).continuousAt.continuousWithinAt
      · exact fun r hr => (hd r (one_pos.trans_le
          (interior_subset hr).1)).differentiableAt.differentiableWithinAt
      intro r hr
      obtain ⟨lo,hi⟩ := Set.mem_Icc.mp (interior_subset hr)
      have h := one_pos.trans_le lo
      rw [(hd r h).deriv]
      have u := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
      rw [Real.log_inv] at u
      have l := mul_le_mul_of_nonneg_left u h.le
      rw [mul_sub,mul_inv_cancel₀ h.ne'] at l
      have p := mul_le_mul_of_nonneg_right (hi.trans hb) (Real.log_nonneg lo)
      linarith
    exact mono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

/-- Upper control of each nonlinear edge when both endpoints are at least L. -/
theorem edge_upper {x y L : ℝ} (hl : 0 < L) (hx : L ≤ x) (hy : L ≤ y) :
    L*((x-y)*(log x-log y)) ≤ (x-y)^2 := by
  have side (a b : ℝ) (ha : L ≤ a) (hb : L ≤ b) (h : b ≤ a) :
      L*((a-b)*(log a-log b)) ≤ (a-b)^2 := by
    have ap := hl.trans_le ha
    have bp := hl.trans_le hb
    have k := Real.log_le_sub_one_of_pos (div_pos ap bp)
    rw [Real.log_div ap.ne' bp.ne'] at k
    have d := mul_le_mul_of_nonneg_right k bp.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ bp.ne'] at d
    have g := sub_nonneg.mpr (Real.log_le_log bp h)
    have q := mul_le_mul_of_nonneg_right hb g
    have u : L*(log a-log b) ≤ a-b := by linarith
    linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)]
  rcases le_total y x with h|h
  · exact side x y hx hy h
  · linarith only [side y x hy hx h]

variable {V E : Type*} [Fintype E]

def energy (a b : E → V) (w : E → ℝ) (h : V → ℝ) : ℝ :=
  ∑ e, w e * (h (a e)-h (b e))^2

def prod (a b : E → V) (w : E → ℝ) (u : V → Pos) : ℝ :=
  ∑ e, w e * ((u (a e)).val-(u (b e)).val) *
    (log (u (a e)).val-log (u (b e)).val)

variable {a b : E → V} {w : E → ℝ}

theorem energy_nonneg (a b : E → V) (hw : ∀ e, 0 ≤ w e) (h : V → ℝ) :
    0 ≤ energy a b w h := sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)

theorem sqrt_bound (a b : E → V) (hw : ∀ e, 0 ≤ w e) (u : V → Pos) :
    4 * energy a b w (fun i => √(u i).val) ≤ prod a b w u := by
  unfold energy prod
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm,mul_assoc (w e)]
  exact mul_le_mul_of_nonneg_left (GK.Research.sqrt_dissipation (u (b e)) (u (a e))) (hw e)

theorem prod_nonneg (a b : E → V) (hw : ∀ e, 0 ≤ w e) (u : V → Pos) :
    0 ≤ prod a b w u :=
  le_trans (mul_nonneg (by norm_num) (energy_nonneg _ _ hw _)) (sqrt_bound a b hw u)

theorem prod_upper (a b : E → V) (hw : ∀ e, 0 ≤ w e)
    {u : V → Pos} {L : ℝ} (hl : 0 < L) (h : ∀ i, L ≤ (u i).val) :
    L * prod a b w u ≤ energy a b w (fun i => (u i).val) := by
  unfold prod energy
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_assoc (w e),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (edge_upper hl (h _) (h _)) (hw e)

theorem entropy_lower {s : Finset V} {p : V → ℝ} {u : V → Pos}
    (h : Normalized s p u) {B : ℝ} (hb : 1 ≤ B) (hB : ∀ i ∈ s, (u i).val ≤ B) :
    (∑ i ∈ s, p i * ((u i).val - 1)^2) ≤ 2*B * entropy s p u := by
  calc
    _ ≤ ∑ i ∈ s, 2*B * (p i * phi (u i).val) - ∑ i ∈ s, 2*B*(p i*(u i).val - p i) := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      have l := mul_le_mul_of_nonneg_left
        (phi_lower (u i).property (hB i hi) hb) (h.nonneg i hi)
      linarith only [l]
    _ = _ := by
      rw [← mul_sum,← mul_sum,sum_sub_distrib,h.mass,h.prob,sub_self,mul_zero,sub_zero]
      rfl

/-- A positive right perturbation can be made arbitrarily small. -/
theorem close_order {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → (1-δ)*X ≤ (1+δ)*Y) : X ≤ Y := by
  by_contra! bad
  let δ := (X-Y)/(X+Y+1)
  have p : 0 < X+Y+1 := by positivity
  have l : 0 < δ := div_pos (sub_pos.mpr bad) p
  have v : δ < 1 := (div_lt_one p).mpr (by linarith)
  have e : δ*(X+Y+1) = X-Y := div_mul_cancel₀ _ p.ne'
  linarith [h δ l v]
end Discovery.Entropy
