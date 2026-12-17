import Kur.Base
import Synergetics.FourierPacking
import CrossMath.Rigidity

/-!
References. `energy` is the energy function studied by S. Ling, R. Xu and
A. S. Bandeira, arXiv:1809.11083 (their E(theta) carries an extra factor
1/2). `Stable` is the second-order (Hessian) condition. Kassabov, Strogatz
and Townsend, arXiv:2105.11406, explain in their abstract why 0.75 is the
best upper bound a purely linear stability analysis can give; the results
below 0.75 in this package are local and conditional (see Kur.Sync and
Kur.Frontier). Full list: Kur.lean.
-/
noncomputable section
namespace Kur
open Real Finset Filter Topology
open CrossMath.Rigidity
variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
def energy (A : Mat n) (θ : Vec n) := ∑ i, ∑ j, A i j * (1-cos (θ i-θ j))
def Stable (A : Mat n) (θ : Vec n) : Prop :=
  ∀ v : Vec n, 0 ≤ ∑ i, ∑ j, A i j * cos (θ i-θ j) * (v i-v j)^2
def traceB (A : Mat n) (θ : Vec n) := ∑ i, ∑ j, A i j * b (cos (θ i-θ j))
theorem lineMin {A : Mat n} {θ : Vec n} (m : IsLocalMin (energy A) θ) (v : Vec n) :
    ∀ᶠ t : ℝ in 𝓝 0, energy A θ ≤ energy A (fun i => θ i + t*v i) := by
  have h : Continuous (fun t : ℝ => fun i => θ i+t*v i) := by fun_prop
  have u : Tendsto (fun t : ℝ => fun i => θ i+t*v i) (𝓝 0) (𝓝 θ) := by
    simpa using h.tendsto 0
  exact u.eventually m

theorem second {A : Mat n} {θ : Vec n} (m : IsLocalMin (energy A) θ) : Stable A θ := by
  intro v
  have lim (x : ℝ) : Tendsto (fun t : ℝ => (sin (t*x)/t)^2) (𝓝[≠] 0) (𝓝 (x^2)) := by
    have d := hasDerivAt_iff_tendsto_slope_zero.mp (((hasDerivAt_id' (0:ℝ)).mul_const x).sin)
    simpa [div_eq_inv_mul] using d.pow 2
  apply ge_of_tendsto (tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ
    (fun j _ => (lim (v i-v j)).const_mul (A i j*cos (θ i-θ j)))))
  have pos := (lineMin m (fun i => 2*v i)).filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have neg := (lineMin m (fun i => -2*v i)).filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  filter_upwards [pos,neg,self_mem_nhdsWithin] with t hp hn ht
  have ht' : t ≠ 0 := ht
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*t^2 by positivity)
  have e : (∑ i, ∑ j, A i j*cos (θ i-θ j)*(sin (t*(v i-v j))/t)^2)*(4*t^2) =
      energy A (fun i => θ i+t*(2*v i)) + energy A (fun i => θ i+t*(-2*v i)) -
      2*energy A θ := by
    simp only [energy,sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show θ i+t*(2*v i)-(θ j+t*(2*v j)) = θ i-θ j+2*(t*(v i-v j)) by ring,
      show θ i+t*(-2*v i)-(θ j+t*(-2*v j)) = θ i-θ j-2*(t*(v i-v j)) by ring,
      cos_add,cos_sub (θ i-θ j) (2*(t*(v i-v j))),div_pow,sin_sq_eq_half_sub]
    field_simp; ring
  rw [mul_comm,e]; linarith

def circle (θ : Vec n) : Sites n 2 := fun i => ![cos (θ i),sin (θ i)]
theorem chord (θ : Vec n) (i j : Fin n) :
    lengthSq (circle θ) i j = 2*(1-cos (θ i-θ j)) := by
  let d := Synergetics.FourierPacking.trigonometric (fun _ : Unit => AddMonoidHom.id ℝ)
    1 (fun _ => 1) one_pos (fun _ => zero_le_one)
  have s : cos (θ i-θ j) = cos (θ i)*cos (θ j)+sin (θ i)*sin (θ j) :=
    d.subtract () _ _
  simp [lengthSq,circle,Fin.sum_univ_two,s]
  linarith [cos_sq_add_sin_sq (θ i),cos_sq_add_sin_sq (θ j)]

theorem trace {A : Mat n} {θ : Vec n} (h : Stable A θ) : 0 ≤ traceB A θ := by
  have c := h (fun i => cos (θ i))
  have s := h (fun i => sin (θ i))
  have eq : 2 * traceB A θ =
      (∑ i, ∑ j, A i j*cos (θ i-θ j)*(cos (θ i)-cos (θ j))^2) +
      ∑ i, ∑ j, A i j*cos (θ i-θ j)*(sin (θ i)-sin (θ j))^2 := by
    simp only [traceB,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have t := chord θ i j
    simp [lengthSq,circle,Fin.sum_univ_two] at t
    unfold b
    linear_combination -(A i j*cos (θ i-θ j))*t
  linarith
end Kur
