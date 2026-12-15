import CrossMath.Response
import Observations.Noise

/-!
# A common consistency test for scaling curves, relaxation and walk moments

This is a quadratic-form certificate for a truncated moment sequence.
It is a necessary test. The explicit five-sample example has an exact
minimum tolerance, with error measured relative to the proposed true value.
-/
noncomputable section
namespace Observations.Moments
open Finset CrossMath Observations.Noise
variable {ι : Type*}

def seq (s : Finset ι) (w r : ι → ℝ) (k : ℕ) := ∑ i ∈ s, w i * r i ^ k

def form (y : ℕ → ℝ) (a b c : ℝ) :=
  a^2*y 0 + 2*a*b*y 1 + (b^2+2*a*c)*y 2 + 2*b*c*y 3 + c^2*y 4

theorem grid (s : Finset ι) (c p : ι → ℝ) (t d : ℝ) (k : ℕ) :
    Response.total s c p (t+k*d) =
      seq s (Response.w c p t) (fun i => Real.exp (p i*d)) k := by
  unfold Response.total seq
  apply sum_congr rfl
  intro i _
  unfold Response.w
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem expansion (s : Finset ι) (w r : ι → ℝ) (a b c : ℝ) :
    form (seq s w r) a b c = ∑ i ∈ s, w i * (a+b*r i+c*(r i)^2)^2 := by
  simp only [form,seq,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem necessary (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (a b c : ℝ) : 0 ≤ form (seq s w r) a b c := by
  rw [expansion]
  exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

theorem power_test (s : Finset ι) (c p : ι → ℝ) (t d a b e : ℝ) :
    0 ≤ form (fun k => Response.total s c p (t+k*d)) a b e := by
  simp_rw [grid]
  apply necessary
  exact fun i _ => (Real.exp_pos _).le

/-- Equalities are informative when all weights are positive. -/
theorem zero_iff (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (a b c : ℝ) :
    form (seq s w r) a b c = 0 ↔ ∀ i ∈ s, a + b*r i + c*(r i)^2 = 0 := by
  rw [expansion, sum_eq_zero_iff_of_nonneg (fun i hi =>
    mul_nonneg (hw i hi).le (sq_nonneg _))]
  constructor
  · intro h i hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (h i hi)).resolve_left (hw i hi).ne')
  · intro h i hi
    rw [h i hi]
    ring

/-- A second realization is a Gram matrix of the vectors x, T x, T² x.
Self-adjointness moves one factor between the two arguments. -/
theorem symmetric [Fintype ι] (T : (ι → ℝ) → (ι → ℝ))
    (adj : ∀ u v, T u ⬝ᵥ v = u ⬝ᵥ T v)
    (x : ι → ℝ) (a b c : ℝ) :
    0 ≤ form (fun k => x ⬝ᵥ T^[k] x) a b c := by
  have h₂ : x ⬝ᵥ T (T x) = T x ⬝ᵥ T x := (adj x (T x)).symm
  have h₃ : x ⬝ᵥ T (T (T x)) = T x ⬝ᵥ T (T x) := (adj x (T (T x))).symm
  have h₄ : x ⬝ᵥ T (T (T (T x))) = T (T x) ⬝ᵥ T (T x) := by
    rw [← adj,← adj]
  change 0 ≤ a^2 * (x ⬝ᵥ x) + 2*a*b*(x ⬝ᵥ T x) + (b^2 + 2*a*c)*(x ⬝ᵥ T (T x)) +
    2*b*c*(x ⬝ᵥ T (T (T x))) + c^2*(x ⬝ᵥ T (T (T (T x))))
  rw [h₃, h₄, add_mul (b^2)]
  have id : b^2 * (x ⬝ᵥ T (T x)) = b^2 * (T x ⬝ᵥ T x) := by rw [h₂]
  rw [id]
  simp only [dotProduct, mul_sum, ← sum_add_distrib]
  apply sum_nonneg
  intro i _
  convert sq_nonneg (a*x i+b*T x i+c*T (T x) i) using 1
  ring

def test (f : ℕ → ℝ) := form f 1 (-4) 3

theorem weights (f : ℕ → ℝ) : test f = f 0 - 8*f 1 + 22*f 2 - 24*f 3 + 9*f 4 := by
  unfold test form
  ring

def sample : ℕ → ℝ
  | 0 => 129
  | 1 => 52
  | 2 => 21
  | 3 => 13
  | _ => 9

theorem deceptive :
    sample 1^2 < sample 0 * sample 2 ∧ sample 2^2 < sample 1 * sample 3 ∧
    sample 3^2 < sample 2 * sample 4 ∧ test sample = -56 := by
  rw [weights]
  norm_num [sample]

/-- If a compatible nonnegative sequence passes the quadratic test, the
relative error must be at least 4 percent. -/
theorem lower (x : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (h : ∀ k ≤ 4, fits 0 r (x k) (sample k))
    (ok : 0 ≤ test x) : 1/25 ≤ r := by
  by_contra! hr
  have h1 : 0 < 1-r := by linarith
  have h2 : 0 < 1+r := by linarith
  have bound (k : ℕ) (hk : k ≤ 4) :
      (1-r) * x k ≤ sample k ∧ sample k ≤ (1+r) * x k := by
    have ha := abs_le.mp (h k hk)
    constructor <;> linarith
  have hi (k : ℕ) (hk : k ≤ 4) := mul_le_mul_of_nonneg_left (bound k hk).1 h2.le
  have lo (k : ℕ) (hk : k ≤ 4) := mul_le_mul_of_nonneg_left (bound k hk).2 h1.le
  rw [weights] at ok
  have ho := mul_nonneg (mul_nonneg h1.le h2.le) ok
  have q0 := hi 0 (by decide)
  have q1 := lo 1 (by decide)
  have q2 := hi 2 (by decide)
  have q3 := lo 3 (by decide)
  have q4 := hi 4 (by decide)
  norm_num [sample] at q0 q1 q2 q3 q4
  linarith only [ho,q0,q1,q2,q3,q4,hr]

def model (k : ℕ) : ℝ := 25/16 * (5 + 81*(1/3:ℝ)^k)

theorem attained : (∀ k ≤ 4, fits 0 (1/25) (model k) (sample k)) ∧ test model = 0 := by
  constructor
  · intro k hk
    interval_cases k <;> norm_num [fits,sample,model,abs_le]
  · rw [weights]
    norm_num [model]

theorem two_terms :
    model = seq univ (fun i : Bool => if i then 125/16 else 2025/16)
        (fun i : Bool => if i then 1 else 1/3) := by
  funext k
  simp [model,seq,Fintype.sum_bool]
  ring

end Observations.Moments
