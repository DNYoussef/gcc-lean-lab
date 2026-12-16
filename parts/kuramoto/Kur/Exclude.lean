import Kur.Stability
import Kur.Population
import Kur.Checks
import Kur.Tail
import Kur.Apply
import GKLogMetric

/-!
References. Equally spaced q-grid states are compared with the twisted states
on circulant networks of R. Yoneda, T. Tatsukawa and J. Teramae,
arXiv:2104.05954, doi:10.1063/5.0054271; their Theorem 2, eqs. (43)-(44)
(arXiv PDF, latest version, p. 6), report a supremum of 0.683875... for
stable nonsynchronous twisted states on circulants. The constant 0.683877 in
`screen` and `exclusion` lies just above that value. For weights in [0, 1]
and grids with at least two points other than the four-point grid, `screen`
bounds total weight under Hessian stability and `exclusion` bounds minimum
row density at a local minimum. Both bounds include population imbalance and
displacement terms. A converse of this kind for grid labellings on every
weighted graph we did not find stated in the sources consulted
(parts/kuramoto/REFERENCES.md). Checked 2026-12-16.
-/

noncomputable section
namespace Kur
open Real Finset
variable {n q : ℕ}
def W (A : Mat n) := ∑ i, ∑ j, A i j
def UnitBox (A : Mat n) := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1
def Dense (A : Mat n) (μ : ℝ) := ∀ i, μ*n ≤ ∑ j, A i j
def displacement (x : ℝ) := 2*|sin (x/2)|
theorem cosdiff (x y : ℝ) : |cos x - cos y| ≤ displacement (x-y) := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)) (abs_nonneg _)
theorem move (x y : ℝ) : displacement (x-y) ≤ displacement x + displacement y := by
  unfold displacement
  rw [sub_div,sin_sub]
  have u := abs_sub (sin (x/2)*cos (y/2)) (cos (x/2)*sin (y/2))
  rw [abs_mul,abs_mul] at u
  linarith [mul_le_of_le_one_right (abs_nonneg (sin (x/2))) (abs_cos_le_one (y/2)),
    mul_le_of_le_one_left (abs_nonneg (sin (y/2))) (abs_cos_le_one (x/2))]
theorem pair {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 4) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (x y c d o : ℝ) :
    a + l*(a*b (cos (x-y))) ≤ F l (c-d) +
      (12*displacement (x-o-c)+12*displacement (y-o-d)) := by
  have H : |cos (x-y)-cos (c-d)| ≤ displacement (x-o-c)+displacement (y-o-d) := by
    apply (cosdiff _ _).trans
    rw [show x-y-(c-d)=x-o-c-(y-o-d) by ring]
    exact move _ _
  have p := (bLip (abs_cos_le_one (x-y)) (abs_cos_le_one (c-d))).trans
    (mul_le_mul_of_nonneg_left H (by norm_num))
  have f := mul_le_mul_of_nonneg_left (le_abs_self (b (cos (x-y))-b (cos (c-d)))) hl
  have g := mul_le_mul_of_nonneg_right hu (abs_nonneg (b (cos (x-y))-b (cos (c-d))))
  have k := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (1+l*b (cos (x-y)))) ha.1
  have j := mul_le_of_le_one_left (le_max_left (0:ℝ) (1+l*b (cos (x-y)))) ha.2
  have U := le_max_right (0:ℝ) (1+l*b (cos (c-d)))
  have r := le_max_left (0:ℝ) (1+l*b (cos (c-d)))
  unfold F
  have nn : 0 ≤ displacement (x-o-c)+displacement (y-o-d) := by unfold displacement; positivity
  rcases max_choice (0:ℝ) (1+l*b (cos (x-y))) with h|h <;> linarith

theorem cert (hq : 2 ≤ q) (ne : q ≠ 4) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 4 ∧ grid q l < 0.683877*q := by
  by_cases u : q ≤ 60
  · obtain ⟨l,v⟩ := checked q hq u ne
    exact valid_grid v
  exact ⟨4/3,by norm_num,by norm_num,tail q (by omega)⟩

def cost (θ : Vec n) (z : Fin n → Fin q) (o : ℝ) :=
  ∑ i, displacement (θ i-o-center (z i))

theorem screen {A : Mat n} {θ : Vec n} (hn : 0 < n) (ha : UnitBox A)
    (h : Stable A θ) (z : Fin n → Fin q) (o : ℝ) (hq : 2 ≤ q) (ne : q ≠ 4) :
    W A < 0.683877*(n:ℝ)^2 + imbalance z^2 + 24*n*cost θ z o := by
  obtain ⟨l,hl,hu,v⟩ := cert hq ne
  have t := mul_nonneg hl (trace h)
  have p := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ =>
    pair hl hu (ha i j) (θ i) (θ j) (center (z i)) (center (z j)) o))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at p
  have q' : 0 < q := by omega
  have pop := population z q' hl hu
  unfold K at pop
  have a := mul_lt_mul_of_pos_left v (show 0 < (n:ℝ)*(n/(q:ℝ)) by positivity)
  rw [show (n:ℝ)*(n/(q:ℝ))*(0.683877*q) = 0.683877*(n:ℝ)^2 by field_simp] at a
  unfold traceB at t
  unfold W cost
  linarith

theorem exclusion {A : Mat n} {θ : Vec n} {μ : ℝ} (hn : 0 < n) (ha : UnitBox A)
    (hd : Dense A μ) (h : IsLocalMin (energy A) θ) (z : Fin n → Fin q)
    (o : ℝ) (hq : 2 ≤ q) (ne : q ≠ 4) :
    μ < 0.683877 + (imbalance z / n)^2 + 24*(cost θ z o / n) := by
  have p := screen hn ha (second h) z o hq ne
  have d := sum_le_sum (s:=univ) (fun i _ => hd i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  unfold W at p
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)^2 by positivity)
  rw [mul_add,mul_add,div_pow,← mul_assoc _ (24:ℝ),mul_comm _ (24:ℝ),mul_assoc (24:ℝ)]
  have np : (n:ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 np),show (n:ℝ)^2*(cost θ z o / n) = n*cost θ z o by field_simp]
  linarith

theorem original {A : Mat n} {θ : Vec n} {μ ε : ℝ} (hn : 0 < n) (ha : UnitBox A)
    (hd : Dense A μ) (h : IsLocalMin (energy A) θ) (z : Fin n → Fin q)
    (o : ℝ) (hq : 2 ≤ q) (ne : q ≠ 4)
    (e : ∀ i, ∃ k : ℤ, |θ i-o-center (z i) - k*(2*π)| ≤ ε) :
    μ < 0.6839 + (imbalance z / n)^2 + 24*ε := by
  have point (i : Fin n) : displacement (θ i-o-center (z i)) ≤ ε := by
    obtain ⟨k,hk⟩ := e i
    generalize θ i-o-center (z i) = x at *
    have H : displacement x = displacement (x-k*(2*π)) := by
      apply (sq_eq_sq₀ (by unfold displacement; positivity) (by unfold displacement; positivity)).mp
      simp only [displacement,mul_pow,sq_abs,sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      rw [cos_sub_int_mul_two_pi]
    rw [H,displacement]
    have u := abs_sin_le_abs (x:=(x-k*(2*π))/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
    linarith
  have r := sum_le_sum (s:=univ) (fun i _ => point i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  have cp : cost θ z o / n ≤ ε := (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by unfold cost; linarith)
  linarith [exclusion hn ha hd h z o hq ne]
end Kur
