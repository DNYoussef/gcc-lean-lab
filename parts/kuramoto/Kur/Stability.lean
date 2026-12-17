import Kur.Base
import Synergetics.FourierPacking
import CrossMath.Rigidity

/-!
Kur.Stability: the energy of identical Kuramoto oscillators and the two facts every local
minimum of it satisfies.

What is proved. `energy A theta = sum_i sum_j A i j (1 - cos (theta i - theta j))` for a real
weight matrix `A` (`Mat`) and a phase vector `theta` (`Vec`). `Stable A theta` says that the
Hessian form `sum_i sum_j A i j cos(theta i - theta j) (v i - v j)^2` is nonnegative for every
`v`. `second`: a local minimum of `energy A` is `Stable` (no assumption on `A`: no symmetry, no
sign). `trace`: a `Stable` state has `traceB A theta >= 0`, where `traceB` is the sum of
`A i j * b(cos(theta i - theta j))` and `b x = x*(1-x)` (Kur.Base). `chord` is the identity
behind `trace`: points of the unit circle at phases `x`, `y` have squared distance
`2*(1 - cos(x - y))`.

Idea. For `second`, add the energies at opposite displacements, which cancels the terms odd in `t`:
for the directions `+-2 t v`, `energy(theta + 2tv) + energy(theta - 2tv) - 2 energy(theta)` equals
`4 * sum A i j cos(theta i - theta j) sin(t (v i - v j))^2`, by `cos(d+s) + cos(d-s) = 2 cos d cos s`
and `1 - cos 2y = 2 sin^2 y`. At a local minimum the left side is nonnegative for small `t`;
dividing by `4 t^2` and letting `t -> 0` (where `sin(t x)^2 / t^2 -> x^2`) gives `Stable`. For
`trace`, test `Stable` on the two real vectors `cos theta` and `sin theta` (the real and imaginary
parts of `e^{i theta}`) and add: the squared differences add up to `2 (1 - cos d)`, so the
Hessian form becomes `2 * sum A (cos d - cos^2 d) = 2 * traceB`.

Comparison with the published route. [LepsveridzeZhang2026], Section 2, eq. (3), states the
second-order test for a complex vector `F`. [LingXuBandeira2019] states that the real Hessian is
positive semidefinite at a local minimizer. A complex test vector gives the sum of two real tests,
one for the real and one for the imaginary part. We did not find a proof of the general
second-order condition in the sources we read, so our finite-difference proof is not compared.
The `trace` inequality is the test with `F(v) = e^{i theta_v}` in the proof
of Lemma 1 of [LepsveridzeZhang2026] (Section 2, their eq. (5), with their `C(x) = cos x - cos^2 x`
equal to our `b(cos x)`); route verdict: same test, written for real and imaginary parts
separately. Weights here are real; theirs are graph weights w_uv. [KassabovStrogatzTownsend2021]
state in the abstract that 0.75 is the best upper bound a purely linear stability analysis can
give; the results below 0.75 in this package are local and conditional (see Kur.Sync and
Kur.Frontier). Full list of sources: Kur.lean.

References.
[LepsveridzeZhang2026] S. Lepsveridze and S. Zhang, "Graphs with connectivity 3/4 - epsilon are
globally synchronizing", arXiv:2608.20010 v1, 2026 (arXiv preprint).
[LingXuBandeira2019] S. Ling, R. Xu and A. S. Bandeira, "On the Landscape of Synchronization
Networks: A Perspective from Nonconvex Optimization", arXiv:1809.11083, SIAM J. Optim. 29 (2019).
Their energy `E(theta)` carries an extra factor 1/2 in front of the double sum.
[KassabovStrogatzTownsend2021] M. Kassabov, S. H. Strogatz and A. Townsend, "Sufficiently dense
Kuramoto networks are globally synchronizing", arXiv:2105.11406, Chaos 31 (2021).
-/
noncomputable section
namespace Kur
open Real Finset Filter Topology
open CrossMath.Rigidity
variable {n : ℕ}
/-- A real `n x n` matrix whose entry `A i j` weights the ordered pair `(i, j)` in the energy. -/
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
/-- A real vector with one entry per oscillator: phases `theta`, or a test direction `v`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ
/-- The Kuramoto energy `sum_i sum_j A i j (1 - cos (theta i - theta j))`. Equal phases give energy
zero for any `A`; if every weight is nonnegative this is a global minimum, since each summand is
nonnegative. Every local minimum satisfies the Hessian condition `Stable` (see `second`). -/
def energy (A : Mat n) (θ : Vec n) := ∑ i, ∑ j, A i j * (1-cos (θ i-θ j))
/-- The second-order condition: the Hessian form of `energy A` at `theta`, namely
`sum_i sum_j A i j cos(theta i - theta j) (v i - v j)^2`, is nonnegative in every direction `v`.
It is exactly the second derivative of `t -> energy A (theta + t v)` at `t = 0`. -/
def Stable (A : Mat n) (θ : Vec n) : Prop :=
  ∀ v : Vec n, 0 ≤ ∑ i, ∑ j, A i j * cos (θ i-θ j) * (v i-v j)^2
/-- `sum_i sum_j A i j * b(cos(theta i - theta j))` with `b x = x*(1-x)`: the Hessian form summed
over the two directions `cos theta`, `sin theta`, divided by 2 (see `trace`). -/
def traceB (A : Mat n) (θ : Vec n) := ∑ i, ∑ j, A i j * b (cos (θ i-θ j))
/-- Along any line through a local minimum the energy is eventually no smaller than at the
point: the line `t -> theta + t v` is continuous and sends `0` to `theta`, so for small `t` it stays
inside the neighbourhood on which `theta` minimizes. -/
theorem lineMin {A : Mat n} {θ : Vec n} (m : IsLocalMin (energy A) θ) (v : Vec n) :
    ∀ᶠ t : ℝ in 𝓝 0, energy A θ ≤ energy A (fun i => θ i + t*v i) := by
  have h : Continuous (fun t : ℝ => fun i => θ i+t*v i) := by fun_prop
  have u : Tendsto (fun t : ℝ => fun i => θ i+t*v i) (𝓝 0) (𝓝 θ) := by
    simpa using h.tendsto 0
  exact u.eventually m

/-- A local minimum of `energy A` is `Stable`: the Hessian form is nonnegative in every direction.
Needs no hypothesis on `A`. See the header for the argument. -/
theorem second {A : Mat n} {θ : Vec n} (m : IsLocalMin (energy A) θ) : Stable A θ := by
  -- Plan: the energy at theta + t*(2v) and theta - t*(2v) are both >= the energy at theta; their
  -- sum minus twice the energy is 4 t^2 times a quantity tending to the Hessian form.
  intro v
  -- the limit (sin(t x)/t)^2 -> x^2 as t -> 0: for t != 0, sin(t x)/t is the slope from 0 to t of
  -- s -> sin(s x); it tends to the derivative x at 0, so its square tends to x^2
  have lim (x : ℝ) : Tendsto (fun t : ℝ => (sin (t*x)/t)^2) (𝓝[≠] 0) (𝓝 (x^2)) := by
    have d := hasDerivAt_iff_tendsto_slope_zero.mp (((hasDerivAt_id' (0:ℝ)).mul_const x).sin)
    simpa [div_eq_inv_mul] using d.pow 2
  -- the Hessian form is the limit of the difference quotients below, so it suffices that they are
  -- nonnegative for t near 0 (t != 0): both line-minimum facts, in directions 2v and -2v, hold there
  apply ge_of_tendsto (tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ
    (fun j _ => (lim (v i-v j)).const_mul (A i j*cos (θ i-θ j)))))
  have pos := (lineMin m (fun i => 2*v i)).filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have neg := (lineMin m (fun i => -2*v i)).filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  filter_upwards [pos,neg,self_mem_nhdsWithin] with t hp hn ht
  have ht' : t ≠ 0 := ht
  -- multiply by 4 t^2 > 0: the quotient is nonnegative iff the second difference is
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*t^2 by positivity)
  -- exact identity: second difference = 4 t^2 * quotient. Per pair, with d = theta i - theta j and
  -- s = 2 t (v i - v j): cos(d+s) + cos(d-s) = 2 cos d cos s and 1 - cos s = 2 sin(s/2)^2
  have e : (∑ i, ∑ j, A i j*cos (θ i-θ j)*(sin (t*(v i-v j))/t)^2)*(4*t^2) =
      energy A (fun i => θ i+t*(2*v i)) + energy A (fun i => θ i+t*(-2*v i)) -
      2*energy A θ := by
    simp only [energy,sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show θ i+t*(2*v i)-(θ j+t*(2*v j)) = θ i-θ j+2*(t*(v i-v j)) by ring,
      show θ i+t*(-2*v i)-(θ j+t*(-2*v j)) = θ i-θ j-2*(t*(v i-v j)) by ring,
      cos_add,cos_sub (θ i-θ j) (2*(t*(v i-v j))),div_pow,sin_sq_eq_half_sub]
    field_simp; ring
  -- the second difference is a sum of two energies (each >= energy theta) minus twice energy theta
  rw [mul_comm,e]; linarith

/-- The point `(cos(theta i), sin(theta i))` of the unit circle for each oscillator, as a
configuration of `n` sites in the plane (the `Sites` type of `CrossMath.Rigidity`). -/
def circle (θ : Vec n) : Sites n 2 := fun i => ![cos (θ i),sin (θ i)]
/-- Chord identity: the squared distance between the circle points of oscillators `i` and `j` is
`2*(1 - cos(theta i - theta j))`. Expand `(cos x - cos y)^2 + (sin x - sin y)^2` and use
`cos^2 + sin^2 = 1` at both phases; `cos(x - y)` is rewritten as `cos x cos y + sin x sin y`. -/
theorem chord (θ : Vec n) (i j : Fin n) :
    lengthSq (circle θ) i j = 2*(1-cos (θ i-θ j)) := by
  let d := Synergetics.FourierPacking.trigonometric (fun _ : Unit => AddMonoidHom.id ℝ)
    1 (fun _ => 1) one_pos (fun _ => zero_le_one)
  have s : cos (θ i-θ j) = cos (θ i)*cos (θ j)+sin (θ i)*sin (θ j) :=
    d.subtract () _ _
  simp [lengthSq,circle,Fin.sum_univ_two,s]
  linarith [cos_sq_add_sin_sq (θ i),cos_sq_add_sin_sq (θ j)]

/-- Trace test: a `Stable` state has `0 <= traceB A theta`. Hypothesis: only `Stable`. Reason: add
the Hessian forms for `v = cos theta` and `v = sin theta`; by `chord` the two squares sum to
`2 (1 - cos d)`, so the total is `2 * sum A (cos d - cos^2 d) = 2 * traceB`. We need it because
In Kur.Exact every difference is a quarter-turn multiple and every weight is nonnegative, so every
term `A * b(cos d)` is nonpositive; the nonnegative total then forces each term to be zero, and an
opposite pair (`cos d = -1`, `b = -2`) must have weight zero. -/
theorem trace {A : Mat n} {θ : Vec n} (h : Stable A θ) : 0 ≤ traceB A θ := by
  -- the two test directions: the real and imaginary parts of e^{i theta}
  have c := h (fun i => cos (θ i))
  have s := h (fun i => sin (θ i))
  -- the sum of the two Hessian forms equals 2 * traceB: per pair, the two squared coordinate
  -- differences add to the squared chord length 2(1 - cos d) (chord), and
  -- cos d * 2(1 - cos d) = 2 b(cos d)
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
