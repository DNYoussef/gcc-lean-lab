import Discovery.SharpRate

/-! Sharpness of the scalar coefficient, and the disconnected case. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

/-- Already a fixed fair coin forces the optimal scalar constant. -/
theorem scalar_constant (c : ℝ) (hc : 0 ≤ c) :
    (∀ x y : Pos, x.val+y.val=2 →
      (phi x.val+phi y.val)/2 ≤ c*(√x.val-√y.val)^2) ↔ 1/2 ≤ c := by
  constructor
  · intro H
    let a : Unit → Bool := fun _ => true
    let b : Unit → Bool := fun _ => false
    let w : Unit → ℝ := fun _ => 1
    have ne : true ≠ false := by decide
    have ctrl : PairControl a b w true false (2*c) := by
      apply (pair_equiv (fun _ => zero_le_one) (by positivity) ne).mp
      intro u hu
      have g := H _ _ hu
      have v := mul_le_mul_of_nonneg_left (GK.Research.sqrt_dissipation (u false) (u true)) hc
      simp only [pairEntropy,prod,a,b,w,Fintype.sum_unique,one_mul]
      linarith only [g,v]
    have t := ctrl (fun i => if i then 1 else 0)
    norm_num [energy,a,b,w] at t
    linarith
  · intro h x y m
    let u : Bool → Pos := fun i => if i then x else y
    have norm : Normalized ({true,false} : Finset Bool) (fun _ => 1/2) u := by
      refine ⟨fun _ _ => by norm_num,by norm_num,?_⟩
      simp [u]
      linarith
    have l := entropy_le_half_osc norm (A := (√x.val-√y.val)^2) (by
      intro i _ j _
      cases i <;> cases j <;> simp only [u,if_true,Bool.false_eq_true,if_false] <;>
        linarith only [sq_nonneg (√x.val-√y.val)])
    simp [u,entropy] at l
    unfold phi
    linarith only [l,mul_le_mul_of_nonneg_right h (sq_nonneg (√x.val-√y.val))]

variable {V E : Type*} [Fintype V] [Fintype E] {a b : E → V} {w : E → ℝ}

/-- If the positive-conductance graph is disconnected, even full support and
small amplitude permit positive entropy with exactly zero dissipation. -/
theorem disconnected_zero (hw : ∀ e, 0 ≤ w e) (hn : ¬Connected a b w)
    {ρ : ℝ} (hr : 0 < ρ) :
    ∃ (p : V → ℝ) (u : V → Pos), Normalized univ p u ∧ (∀ k, 0 < p k) ∧
      Near ρ u ∧ 0 < entropy univ p u ∧ prod a b w u = 0 := by
  unfold Connected at hn
  push_neg at hn
  obtain ⟨i,j,no⟩ := hn
  obtain ⟨f,fi,fj,ef⟩ := cut hw no
  obtain ⟨p,hp,hs,v⟩ := spread i j (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have pos : 0 < variance univ p f := by
    have g := v f
    rw [fi,fj] at g
    linarith
  let δ := min ρ (1/2)
  have d : 0 < δ := lt_min hr (by norm_num)
  have lt : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨t,u,tp,norm,_,small,H,D⟩ :=
    finite_probe a b hw (fun k _ => (hp k).le) hs f d lt
  have ep := pos_of_mul_pos_right
    ((mul_pos (pow_pos tp _) pos).trans_le H) (show 0 ≤ 2*(1+δ) by positivity)
  have zp := prod_nonneg a b hw u
  rw [ef,mul_zero] at D
  have eq : prod a b w u = 0 := by
    exact le_antisymm (nonpos_of_mul_nonpos_right D (sub_pos.mpr lt)) zp
  exact ⟨p,u,norm,hp,fun k => (small k).trans (min_le_left _ _),ep,eq⟩

theorem disconnected_minimum (hw : ∀ e, 0 ≤ w e) (hn : ¬Connected a b w)
    {ρ : ℝ} (hr : 0 < ρ) :
    IsLeast (rates a b w (fun p u => (∀ k, 0 < p k) ∧ Near ρ u)) 0 := by
  obtain ⟨p,u,m,hp,h,ent,d⟩ := disconnected_zero hw hn hr
  constructor
  · exact ⟨(p,u),⟨m,hp,h⟩,ent,by simp only [d,zero_div]⟩
  · rintro _ ⟨x,_,pos,rfl⟩
    exact div_nonneg (prod_nonneg a b hw x.2) pos.le
end Discovery.Entropy
