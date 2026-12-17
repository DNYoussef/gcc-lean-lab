import Kur.Exclude

/-!
References. The test direction exp(i a_j) (1 + 1.4 i u_j), whose real and
imaginary parts are `X` and `Y`, is the bulk test function
F(v) = i^j (1 + i t_v) of S. Lepsveridze and S. Zhang, arXiv:2608.20010 v1,
Section 4, eq. (14), with i^j replaced by exp(i a_j) and t_v = 1.4 u_v.
Credit for the test function is theirs. Checked in the arXiv PDF 2026-12-16.
-/
noncomputable section
namespace Kur
open Real Finset Filter Topology
set_option maxHeartbeats 1200000
variable {n : ℕ}
theorem stationary {A : Mat n} {θ : Vec n} (h : IsLocalMin (energy A) θ) (v : Vec n) :
    ∑ i, ∑ j, A i j * (sin (θ i-θ j)*(v i-v j)) = 0 := by
  let f := fun t : ℝ => energy A (fun i => θ i + t*v i)
  have m : IsLocalMin f 0 := by
    have e : f 0 = energy A θ := by simp [f]
    change ∀ᶠ t in 𝓝 0, f 0 ≤ f t
    rw [e]; exact lineMin h v
  have d : HasDerivAt f (∑ i, ∑ j, A i j * (sin (θ i-θ j)*(v i-v j))) 0 := by
    unfold f energy
    refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => ?_))
    have p (k : Fin n) := ((hasDerivAt_id' (0:ℝ)).mul_const (v k)).const_add (θ k)
    convert (((((p i).sub (p j)).cos).const_sub 1).const_mul (A i j)) using 1
    simp
  exact d.deriv.symm.trans m.deriv_eq_zero

def X (a x : ℝ) := cos a - 1.4*x*sin a
def Y (a x : ℝ) := sin a + 1.4*x*cos a
def J (d x y : ℝ) :=
  cos (d+(x-y)) * (1+0.98*(x^2+y^2)-(1+1.96*x*y)*cos d+1.4*(x-y)*sin d) +
  sin (d+(x-y)) * (x-y)
theorem expand (a b x y : ℝ) :
    2*J (a-b) x y =
    cos ((a+x)-(b+y))*((X a x-X b y)^2+(Y a x-Y b y)^2) +
      2*(sin ((a+x)-(b+y))*(x-y)) := by
  have e : (X a x-X b y)^2+(Y a x-Y b y)^2 =
      2*(1+0.98*(x^2+y^2)-(1+1.96*x*y)*cos (a-b)+1.4*(x-y)*sin (a-b)) := by
    unfold X Y
    rw [cos_sub,sin_sub]
    linear_combination (1+1.96*x^2)*sin_sq_add_cos_sq a + (1+1.96*y^2)*sin_sq_add_cos_sq b
  rw [e,J,show a-b+(x-y)=a+x-(b+y) by ring]; ring

theorem shear {A : Mat n} {a u : Vec n} (h : IsLocalMin (energy A) (a+u)) :
    0 ≤ ∑ i, ∑ j, A i j * J (a i-a j) (u i) (u j) := by
  have s := stationary h u
  have p := second h (fun i => X (a i) (u i))
  have r := second h (fun i => Y (a i) (u i))
  have z := add_nonneg p r
  have v := add_nonneg z (show 0 ≤ 2 * (∑ i, ∑ j, A i j * (sin ((a+u) i-(a+u) j)*(u i-u j))) by rw [s]; norm_num)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<2 by norm_num)
  simp only [mul_sum,← sum_add_distrib,Pi.add_apply] at v ⊢
  apply v.trans
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    linear_combination -(A i j) * expand (a i) (a j) (u i) (u j))

theorem smallSin {t : ℝ} (h : |t| ≤ 0.01) :
    |sin t - t| ≤ 0.002*t^2 ∧ |t*cos t - sin t| ≤ 0.007*t^2 ∧
    0.999*t^2 ≤ t*sin t ∧ t*sin t ≤ t^2 := by
  have f := sin_bound (show |t| ≤ 1 by linarith)
  have r : |t^3| ≤ 0.01*t^2 := by
    rw [abs_pow,pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have m : |t|^4 ≤ 0.0001*t^2 := by
    rw [show (4:ℕ)=2+2 by rfl,pow_add,sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs t,abs_nonneg t]) (sq_nonneg _)
  have k : |sin t-t| ≤ 0.002*t^2 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp r,abs_le.mp f,sq_nonneg t]
  have w : |t*(1-cos t)| ≤ 0.005*t^2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one t))]
    nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (cos_le_one t)),
      one_sub_sq_div_two_le_cos (x:=t)]
  have l := mul_le_mul h k (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at l
  have b := mul_le_mul_of_nonneg_left (abs_sin_le_abs (x:=t)) (abs_nonneg t)
  rw [← abs_mul,← sq,sq_abs] at b
  refine ⟨k,?_,?_,(le_abs_self _).trans b⟩
  · rw [abs_le]; constructor <;> linarith [abs_le.mp w,abs_le.mp k]
  · linarith [abs_le.mp l,sq_nonneg t]
