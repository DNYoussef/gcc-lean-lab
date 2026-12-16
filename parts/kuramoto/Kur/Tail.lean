import Kur.Base
noncomputable section
namespace Kur
open Real Finset intervalIntegral
def g := F (4/3)
theorem cg : Continuous g := by unfold g F b; fun_prop
theorem expansion (x : ℝ) :
    1+4/3*b (cos x) = 1/3+4/3*cos x-2/3*cos (2*x) := by
  unfold b; rw [cos_two_mul]; ring
theorem curve (x t : ℝ) :
    2*g x - 4*t^2 ≤ g (x+t)+g (x-t) := by
  unfold g F
  rcases le_total (1+4/3*b (cos x)) 0 with h|h
  · rw [max_eq_left h]
    linarith [sq_nonneg t,le_max_left (0:ℝ) (1+4/3*b (cos (x+t))),
      le_max_left (0:ℝ) (1+4/3*b (cos (x-t)))]
  rw [max_eq_right h,expansion,expansion,expansion]
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  rw [mul_add 2 x t,mul_sub 2 x t,cos_add,cos_sub,cos_add,cos_sub]
  have u := mul_nonneg (sub_nonneg.mpr (cos_le_one x)) (sub_nonneg.mpr (cos_le_one t))
  have v := mul_nonneg (sub_nonneg.mpr (neg_one_le_cos (2*x))) (sub_nonneg.mpr (cos_le_one (2*t)))
  linarith [one_sub_sq_div_two_le_cos (x:=t),one_sub_sq_div_two_le_cos (x:=2*t)]

theorem cell (x h : ℝ) (hp : 0 ≤ h) :
    2*h*g x - 4*h^3/3 ≤ ∫ y in x-h..x+h, g y := by
  have m := integral_mono_on (μ:=MeasureTheory.volume) hp
    (f:=fun t => 2*g x - 4*t^2) (g:=fun t => g (x+t)+g (x-t))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; have := cg; fun_prop)
    (fun t _ => curve x t)
  have c := cg
  rw [integral_sub (by exact continuous_const.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; fun_prop),integral_const,integral_const_mul,integral_pow,
    integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_comp_add_left,integral_comp_sub_left,add_zero,sub_zero,sub_zero,add_comm (∫ t in x..x+h, g t),
    integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)] at m
  norm_num at m
  linarith

theorem period : Function.Periodic g (2*π) := by
  intro t; unfold g F; rw [cos_add_two_pi]
theorem integralG : (∫ y in -π..π, g y) = 4*π/9+5*√3/3 := by
  have half : (∫ y in (0 : ℝ)..π, g y) = 2*π/9+5*√3/6 := by
    let a := 2*π/3
    have ha : 0 ≤ a := by unfold a; positivity
    have hp : a ≤ π := by unfold a; linarith [pi_pos]
    have hc : cos a = -1/2 := by
      rw [show a = π-π/3 by unfold a; ring,cos_pi_sub,cos_pi_div_three]; ring
    have hz : (∫ y in a..π, g y) = 0 := by
      have hh : (∫ y in a..π, g y) = ∫ _ in a..π, (0:ℝ) := by
        apply integral_congr
        rw [Set.uIcc_of_le hp]
        intro y hy
        apply max_eq_left
        have hy' := cos_le_cos_of_nonneg_of_le_pi ha hy.2 hy.1
        unfold b; nlinarith
      simpa using hh
    rw [← integral_add_adjacent_intervals (cg.intervalIntegrable 0 a) (cg.intervalIntegrable a π),hz,add_zero]
    let H := fun x : ℝ => x/3+4/3*sin x-1/3*sin (2*x)
    have dh : ∀ x ∈ Set.uIcc 0 a, HasDerivAt H (g x) x := by
      rw [Set.uIcc_of_le ha]
      intro x hx
      have hv := cos_le_cos_of_nonneg_of_le_pi hx.1 hp hx.2
      have he : g x = 1+4/3*b (cos x) := by
        apply max_eq_right
        unfold b; nlinarith [cos_le_one x]
      rw [he,expansion]
      have h := (((hasDerivAt_id' x).div_const 3).add ((hasDerivAt_sin x).const_mul (4/3))).sub
        ((((hasDerivAt_id' x).const_mul 2).sin).const_mul (1/3))
      convert h using 1 <;> ring
    rw [integral_eq_sub_of_hasDerivAt dh (cg.intervalIntegrable _ _)]
    have hs : sin a = √3/2 := by
      rw [show a = π-π/3 by unfold a; ring, sin_pi_sub,sin_pi_div_three]
    unfold H
    rw [sin_two_mul,hs,hc,mul_zero,sin_zero]
    unfold a; ring
  have e : (∫ y in -π..0, g y) = ∫ y in (0 : ℝ)..π, g y := by
    have h := integral_comp_sub_left (a:=0) (b:=π) g 0
    simp only [zero_sub, sub_zero] at h
    rw [← h]
    simp [g,F,cos_neg]
  rw [← integral_add_adjacent_intervals (cg.intervalIntegrable (-π) 0) (cg.intervalIntegrable 0 π),e,half]
  ring

theorem tail (q : ℕ) (hq : 61 ≤ q) : grid q (4/3) < 0.683877*q := by
  let h := π / q
  have q' : (61:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ) < q := by linarith
  have hp : 0 < h := by unfold h; positivity
  have hq' : q * h = π := by unfold h; field_simp
  have hb : h ≤ 0.052 := by unfold h; rw [div_le_iff₀ qp]; linarith [pi_lt_d20]
  let a := fun i : ℕ => i * step q - h
  have st : step q = 2*h := by unfold step h; ring
  have m (i : ℕ) : 2*h*g (i*step q) - 4*h^3/3 ≤ ∫ y in a i..a (i+1), g y := by
    rw [show a (i+1) = i*step q+h by unfold a; push_cast; rw [st]; ring]
    exact cell _ _ hp.le
  have z := sum_le_sum (s:=range q) (fun i _ => m i)
  rw [sum_integral_adjacent_intervals (a:=a) (f:=g) (fun i _ => cg.intervalIntegrable _ _),
    show a 0 = -h by simp [a],show a q = -h+2*π by unfold a; rw [st]; linarith,
    period.intervalIntegral_add_eq (-h) (-π),show -π+2*π = π by ring,integralG,
    sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at z
  change 2*h*grid q (4/3) - q*(4*h^3/3) ≤ _ at z
  have sq : √3 ≤ (1.732051:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have e : (q:ℝ)*(4*h^3/3) ≤ 4*π*0.052^2/3 := by
    rw [show (q:ℝ)*(4*h^3/3)=4*(q*h)*h^2/3 by ring,hq']
    gcongr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*h by positivity)
  linarith [pi_gt_d20]
end Kur
