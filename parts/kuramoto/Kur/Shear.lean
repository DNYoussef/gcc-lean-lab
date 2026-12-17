import Kur.Exclude

/-!
Kur.Shear: the Hessian test for a state `a + u` that is a small offset `u` from a configuration
`a`, and the small-angle bounds used with it.

What is proved. `stationary`: at a local minimum `theta` of `energy A`, the first-order condition
`sum_i sum_j A i j sin(theta i - theta j) (v i - v j) = 0` holds for every direction `v` (no
symmetry of `A` needed). `shear`: for a local minimum `a + u`,
`0 <= sum_i sum_j A i j * J (a i - a j) (u i) (u j)`, where `J` (below) is an explicit trigonometric
expression. `smallSin`: for `|t| <= 0.01`, four elementary bounds on `sin t` and `t cos t`.

Idea. Apply the Hessian condition (`second`, Kur.Stability) to the real and imaginary parts
`X`, `Y` of the complex vector `exp(i a_j) * (1 + 1.4 i u_j)`: the unit vector at the reference
phase `a_j`, tilted to first order by `1.4 u_j`. Add twice the first-order identity
`stationary` with `v = u`, which is zero. For one pair the sum of the two squared differences
`(X_i - X_j)^2 + (Y_i - Y_j)^2` is the squared modulus of a difference of complex numbers (`expand`),
and the result per pair is `2 * J`. Later files bound `J` edge by edge when `a` differs by
quarter turns (Kur.Edges).

Comparison with the published route. The test vector is the bulk test function
`F(v) = i^j (1 + i t_v)` of [LepsveridzeZhang2026], Section 4, eq. (14): cluster `j` sits near the
phase `j*pi/2`, `i^j` is `exp(i j pi/2)`, and `t_v` is a centered offset on the bulk. The Lean
vector replaces `i^j` by `exp(i a_j)` (a general reference phase) and `t_v` by `1.4 u_j`, a tuned
constant. [LepsveridzeZhang2026] pair the Hessian test
with the first-order condition tested against the offsets (their Lemma 5 cancels the
adjacent-cluster terms linear in the offsets; we add twice `stationary` with `v = u`).
[OKeeffe2026], Section V, eq. (11), uses the profile `F(t) = 1 + l t^2 + i k t` with `k = 1.377`
times the cluster phase `i^j`: groups 0 and 2 counter-rotate, groups 1 and 3 are sheared, and there
is a quadratic term. Route verdict: variant of the Lepsveridze-Zhang test; confidence
medium (we read their definition of `F` and Lemmas 5 to 7, not every estimate that follows).
Credit for the test function is theirs.

References.
[LepsveridzeZhang2026] S. Lepsveridze and S. Zhang, "Graphs with connectivity 3/4 - epsilon are
globally synchronizing", arXiv:2608.20010 v1, 2026 (arXiv preprint).
Eq. (14) checked in the arXiv v1 PDF on 2026-12-16.
[OKeeffe2026] K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks is at
most 0.717", arXiv:2611.40684, 2026 (arXiv preprint).
-/
noncomputable section
namespace Kur
open Real Finset Filter Topology
set_option maxHeartbeats 1200000
variable {n : ℕ}
/-- First-order condition. If `theta` is a local minimum of `energy A`, then for every direction
`v`, `sum_i sum_j A i j sin(theta i - theta j) (v i - v j) = 0`. Reason: `t -> energy A (theta + t v)`
has a local minimum at `t = 0`, so its derivative there, which is this sum, vanishes. -/
theorem stationary {A : Mat n} {θ : Vec n} (h : IsLocalMin (energy A) θ) (v : Vec n) :
    ∑ i, ∑ j, A i j * (sin (θ i-θ j)*(v i-v j)) = 0 := by
  let f := fun t : ℝ => energy A (fun i => θ i + t*v i)
  -- it has a local minimum at t = 0 (by `lineMin`)
  have m : IsLocalMin f 0 := by
    have e : f 0 = energy A θ := by simp [f]
    change ∀ᶠ t in 𝓝 0, f 0 ≤ f t
    rw [e]; exact lineMin h v
  -- its derivative at 0, term by term (chain rule for cos): the derivative of
  -- A (1 - cos(d + t e)) at t = 0 is A sin(d) e, with d = theta i - theta j, e = v i - v j
  have d : HasDerivAt f (∑ i, ∑ j, A i j * (sin (θ i-θ j)*(v i-v j))) 0 := by
    unfold f energy
    refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => ?_))
    have p (k : Fin n) := ((hasDerivAt_id' (0:ℝ)).mul_const (v k)).const_add (θ k)
    convert (((((p i).sub (p j)).cos).const_sub 1).const_mul (A i j)) using 1
    simp
  exact d.deriv.symm.trans m.deriv_eq_zero

/-- Real part of `exp(i a) * (1 + 1.4 i x)`: `cos a - 1.4 x sin a`. -/
def X (a x : ℝ) := cos a - 1.4*x*sin a
/-- Imaginary part of `exp(i a) * (1 + 1.4 i x)`: `sin a + 1.4 x cos a`. -/
def Y (a x : ℝ) := sin a + 1.4*x*cos a
/-- The pair term of the Hessian test, with `d = a i - a j`, `x = u i`, `y = u j`:
`cos(d + (x - y)) * (1 + 0.98 (x^2 + y^2) - (1 + 1.96 x y) cos d + 1.4 (x - y) sin d)
 + sin(d + (x - y)) * (x - y)`. By `expand`, for the pair `(i, j)` it equals half the combined (unweighted)
Hessian contribution of `X` and `Y`, plus the full (unweighted) first-order contribution in direction `u`. -/
def J (d x y : ℝ) :=
  cos (d+(x-y)) * (1+0.98*(x^2+y^2)-(1+1.96*x*y)*cos d+1.4*(x-y)*sin d) +
  sin (d+(x-y)) * (x-y)
/-- Pair identity. With `theta = a + u`, twice `J (a - b) x y` equals
`cos(theta_a - theta_b) * ((X a x - X b y)^2 + (Y a x - Y b y)^2) + 2 sin(theta_a - theta_b) (x - y)`,
where `theta_a = a + x` and `theta_b = b + y`. The first product is the pair's Hessian term for the
two test vectors, the second is twice the pair's first-order term. -/
theorem expand (a b x y : ℝ) :
    2*J (a-b) x y =
    cos ((a+x)-(b+y))*((X a x-X b y)^2+(Y a x-Y b y)^2) +
      2*(sin ((a+x)-(b+y))*(x-y)) := by
  -- the sum of squares is |F_a - F_b|^2 with F_a = exp(i a)(1 + 1.4 i x), F_b = exp(i b)(1 + 1.4 i y):
  -- the squared moduli give 1 + 1.96 x^2 and 1 + 1.96 y^2 (sin^2 + cos^2 = 1), and subtracting
  -- twice Re(F_a conj F_b) contributes -2 (1 + 1.96 x y) cos(a - b) + 2.8 (x - y) sin(a - b)
  have e : (X a x-X b y)^2+(Y a x-Y b y)^2 =
      2*(1+0.98*(x^2+y^2)-(1+1.96*x*y)*cos (a-b)+1.4*(x-y)*sin (a-b)) := by
    unfold X Y
    rw [cos_sub,sin_sub]
    linear_combination (1+1.96*x^2)*sin_sq_add_cos_sq a + (1+1.96*y^2)*sin_sq_add_cos_sq b
  -- substitute and use a - b + (x - y) = (a + x) - (b + y)
  rw [e,J,show a-b+(x-y)=a+x-(b+y) by ring]; ring

/-- Hessian test. If `a + u` is a local minimum of `energy A`, then
`0 <= sum_i sum_j A i j * J (a i - a j) (u i) (u j)`. No hypothesis on `A` or `a`. Reason: add the
Hessian forms for `X` and `Y`, and twice the vanishing first-order sum for the direction `u`; by
`expand` the total is twice the stated sum. -/
theorem shear {A : Mat n} {a u : Vec n} (h : IsLocalMin (energy A) (a+u)) :
    0 ≤ ∑ i, ∑ j, A i j * J (a i-a j) (u i) (u j) := by
  -- three nonnegative quantities: the Hessian forms of X and of Y, and twice the first-order sum
  -- (zero by `stationary`, hence also nonnegative)
  have s := stationary h u
  have p := second h (fun i => X (a i) (u i))
  have r := second h (fun i => Y (a i) (u i))
  have z := add_nonneg p r
  have v := add_nonneg z (show 0 ≤ 2 * (∑ i, ∑ j, A i j * (sin ((a+u) i-(a+u) j)*(u i-u j))) by rw [s]; norm_num)
  -- it is enough to show 0 <= 2 * (the sum), since 2 > 0; this is the sum of the three terms
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<2 by norm_num)
  simp only [mul_sum,← sum_add_distrib,Pi.add_apply] at v ⊢
  apply v.trans
  -- equality term by term is exactly `expand`, multiplied by A i j
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    linear_combination -(A i j) * expand (a i) (a j) (u i) (u j))

/-- Small-angle bounds for `|t| <= 0.01`: `|sin t - t| <= 0.002 t^2`,
`|t cos t - sin t| <= 0.007 t^2`, `0.999 t^2 <= t sin t` and `t sin t <= t^2`. Reason: Taylor
remainder `|sin t - (t - t^3/6)| <= (5/96) t^4` for `|t| <= 1` gives the first; the second follows
from `|t (1 - cos t)| <= |t| t^2/2 <= 0.005 t^2` plus the first; the third from the first times
`|t| <= 0.01`; the fourth from `|sin t| <= |t|`. -/
theorem smallSin {t : ℝ} (h : |t| ≤ 0.01) :
    |sin t - t| ≤ 0.002*t^2 ∧ |t*cos t - sin t| ≤ 0.007*t^2 ∧
    0.999*t^2 ≤ t*sin t ∧ t*sin t ≤ t^2 := by
  -- Taylor bound for sin on |t| <= 1, with the remainder (5/96) t^4
  have f := sin_bound (show |t| ≤ 1 by linarith)
  -- |t|^3 <= 0.01 t^2 and |t|^4 <= 0.0001 t^2, since |t| <= 0.01
  have r : |t^3| ≤ 0.01*t^2 := by
    rw [abs_pow,pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have m : |t|^4 ≤ 0.0001*t^2 := by
    rw [show (4:ℕ)=2+2 by rfl,pow_add,sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs t,abs_nonneg t]) (sq_nonneg _)
  -- |sin t - t| <= |t|^3/6 + (5/96)|t|^4 <= 0.002 t^2
  have k : |sin t-t| ≤ 0.002*t^2 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp r,abs_le.mp f,sq_nonneg t]
  -- 0 <= 1 - cos t <= t^2/2, so |t (1 - cos t)| <= |t| t^2/2 <= 0.005 t^2
  have w : |t*(1-cos t)| ≤ 0.005*t^2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one t))]
    nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (cos_le_one t)),
      one_sub_sq_div_two_le_cos (x:=t)]
  -- |t| * |sin t - t| <= 0.01 * 0.002 t^2, which gives 0.999 t^2 <= t sin t below
  have l := mul_le_mul h k (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at l
  -- |t sin t| <= t^2 since |sin t| <= |t|
  have b := mul_le_mul_of_nonneg_left (abs_sin_le_abs (x:=t)) (abs_nonneg t)
  rw [← abs_mul,← sq,sq_abs] at b
  -- the four bounds: k; t cos t - sin t = t (cos t - 1) + (t - sin t); t sin t >= t^2 - 0.00002 t^2
  refine ⟨k,?_,?_,(le_abs_self _).trans b⟩
  · rw [abs_le]; constructor <;> linarith [abs_le.mp w,abs_le.mp k]
  · linarith [abs_le.mp l,sq_nonneg t]
