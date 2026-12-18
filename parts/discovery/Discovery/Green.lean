import Discovery.SharpRate

/-! Checking a proposed resistance table on a finite symmetric network.
An ordered pair receives half its undirected conductance.

What is proved, in plain words. A finite network has symmetric nonnegative conductances A i j
between vertices i, j. Its Laplacian acts by (lap A f) k = sum over l of A k l * (f k - f l), and
its energy form is form A f g = sum over ordered pairs of (A i j / 2)(f i - f j)(g i - g j), so each
undirected edge is counted once overall. This file turns an explicit "Green kernel" G into a proof
of the exact resistance diameter, with no search over potentials:
* `parts`: summation by parts, form A f g = sum over k of f k * (lap A g) k.
* `form_sq`: Cauchy-Schwarz for the form, form(f, g)^2 <= energy f * energy g.
* `dual`: for symmetric A, a solution g of the unit current equation lap A g = delta_i - delta_j
  satisfies form(f, g) = f i - f j for every f. `drop_control`: if the conductances are also
  nonnegative, the energy of g equals the potential drop g i - g j (the effective resistance between
  i and j), and (f i - f j)^2 <= (g i - g j) * energy f for every f.
* `controls_iff`: for symmetric nonnegative A, if a table G satisfies
  lap A (G i) k = delta i k - c with the same constant c for every row i, and the
  potential drop `drop G i j` is at most R for all pairs and equal to R > 0 for some pair, then the
  statement "(h i - h j)^2 <= r * energy h for all potentials h and all pairs i, j" holds exactly
  when R <= r. So R is the resistance diameter.
* `rate_of_controls`: for nonnegative conductances and R > 0, if that criterion holds and the test
  admits every full-support experiment within some radius rho > 0 of the constant density 1, then
  over normalized experiments passing the test with H > 0 the infimum of dissipation over entropy is
  exactly 8/R and every such quotient exceeds it.

Idea of the argument. Subtracting two solutions G i and G j of the point-source equation removes the
constant c, leaving a solution of the unit current equation from i to j. By `dual` the form of f
against that solution reads off f i - f j, so Cauchy-Schwarz bounds (f i - f j)^2 by the energy of
the solution times the energy of f; the energy of the solution is its drop. For a positive drop d,
taking f = g gives d^2 <= r d for any valid constant r, so r must be at least d.

Comparison with the literature. That the effective resistance between two nodes is the potential
drop of the unit current potential, that this equals the energy of the unit current flow, and that it
can be written with the Green operator (the pseudoinverse of the Laplacian) are stated in
[EricsonEtAl2014] (Sections 5.2 and 5.5, around equation (5.1) and Remark 5.8; the energy of a
potential v is v^T L v there). The variational side, the minimum energy of functions that equal 0 at
one node and 1 at the other is the reciprocal 1/R_eff, is in Section 6.1 of [EricsonEtAl2014]
(equation (6.1) and Proposition 6.1), and appears for the gasket as the definition of the resistance
metric in [CucuringuStrichartz2008]. The inequality (f i - f j)^2 <= R_eff energy f, with R_eff
the least such constant, is that variational statement: for distinct points with positive finite
resistance, rescale a potential with nonzero gap to boundary values 0 and 1, and the minimum energy
then identifies the least constant in the squared-gap bound. Our route to it is a variant:
the capacity identity of [EricsonEtAl2014] yields the squared-gap bound by rescaling, while the
proof here obtains it directly by applying Cauchy-Schwarz to the energy form and the unit current
potential. The use of a table G with
lap A (G i) = delta i - c as a certificate for the diameter, and its link to the entropy rate 8/R,
were not found stated in the sources consulted.

References
[EricsonEtAl2014] J. Ericson, P. Poggi-Corradini, H. Zhang, "Effective resistance on graphs and the
  Epidemic quasimetric", Involve 7 (2014) 97-124, arXiv:1210.1460.
[CucuringuStrichartz2008] M. Cucuringu, R. S. Strichartz, "Infinitesimal resistance metrics on
  Sierpinski gasket type fractals", Analysis 28 (2008) 319-331, doi:10.1524/anly.2008.0917. -/
noncomputable section
namespace Discovery.Green
open Finset Real GK GK.EntropyMixing
open Discovery.Entropy (energy Controls PairControl)

variable {I : Type*} [Fintype I]
omit [Fintype I] in
/-- The conductance of an ordered pair: half the undirected conductance, so that summing over all
ordered pairs counts each undirected edge once. -/
def weight (A : I → I → ℝ) (e : I × I) : ℝ := A e.1 e.2 / 2
/-- The graph Laplacian: (lap A f) k is the sum over l of A k l * (f k - f l), the net current
leaving vertex k when f is the voltage (conductance times voltage difference, summed over l). -/
def lap (A : I → I → ℝ) (f : I → ℝ) (k : I) : ℝ :=
  ∑ l, A k l*(f k-f l)

/-- The bilinear energy form: sum over ordered pairs e of weight e * (f e.1 - f e.2) * (g e.1 - g e.2).
With g = f it is the energy of f. -/
def form (A : I → I → ℝ) (f g : I → ℝ) : ℝ :=
  ∑ e : I × I, weight A e * (f e.1-f e.2) * (g e.1-g e.2)

variable {A : I → I → ℝ}

omit [Fintype I] in
/-- The pair weights are nonnegative when the conductances are. -/
theorem weight_nn (nn : ∀ i j, 0 ≤ A i j) (e : I × I) : 0 ≤ weight A e :=
  div_nonneg (nn _ _) (by norm_num)

/-- Summation by parts (the discrete Green identity): for symmetric A, the form of f against g
equals sum over k of f k * (lap A g) k. -/
theorem parts (sym : ∀ i j, A i j = A j i) (f g : I → ℝ) :
    form A f g = ∑ k, f k * lap A g k := by
  -- F i j = f i * A i j * (g i - g j). The pair term of the form is the average of F i j and F j i,
  -- because A is symmetric and (f i - f j)(g i - g j) = f i (g i - g j) + f j (g j - g i).
  let F := fun i j => f i * (A i j * (g i-g j))
  have point (i j : I) : weight A (i,j) * (f i-f j) * (g i-g j) =
      (F i j + F j i) / 2 := by
    simp only [weight,F]
    rw [sym j i]
    ring
  -- Swapping the order of the double sum shows the two halves have equal totals.
  have swap : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := sum_comm
  have hh : (∑ k, f k * lap A g k) = ∑ i, ∑ j, F i j := by
    simp only [lap,Finset.mul_sum,F]
  rw [form,Fintype.sum_prod_type,hh]
  simp only [point,← sum_div,sum_add_distrib,swap]
  ring

/-- Cauchy-Schwarz for the form: form(f, g)^2 <= energy f * energy g (needs nonnegative
conductances so that the square roots of the pair weights exist). -/
theorem form_sq (nn : ∀ i j, 0 ≤ A i j) (f g : I → ℝ) :
    form A f g ^ 2 ≤ energy Prod.fst Prod.snd (weight A) f *
      energy Prod.fst Prod.snd (weight A) g := by
  -- Write each energy as a sum of squares of v z e = sqrt(weight e) * (z e.1 - z e.2), and the form
  -- as the dot product of v f with v g. Then apply the finite Cauchy-Schwarz inequality.
  let v (z : I → ℝ) (e : I × I) := √(weight A e)*(z e.1-z e.2)
  have vv (z : I → ℝ) : (∑ e, (v z e)^2) = energy Prod.fst Prod.snd (weight A) z := by
    apply sum_congr rfl
    intro e _
    simp only [v,mul_pow,sq_sqrt (weight_nn nn e)]
  have cross : (∑ e, v f e * v g e) = form A f g := by
    apply sum_congr rfl
    intro e _
    unfold v
    rw [mul_mul_mul_comm,← sq,sq_sqrt (weight_nn nn e),mul_assoc]
  rw [← vv,← vv,← cross]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

variable [DecidableEq I]
/-- The point mass at i: 1 at k = i, else 0. -/
def delta (i k : I) : ℝ := if i = k then 1 else 0

/-- The unit current equation: for symmetric A, if lap A g = delta_i - delta_j (one unit of current
enters at i and leaves at j), then form(f, g) = f i - f j for every f. By summation by parts the form is
sum f k (delta i k - delta j k), which picks out f i - f j. -/
theorem dual (sym : ∀ i j, A i j = A j i) {i j : I} {g : I → ℝ}
    (eq : ∀ k, lap A g k = delta i k - delta j k) (f : I → ℝ) :
    form A f g = f i - f j := by
  rw [parts sym]
  simp only [eq,delta,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]

/-- A potential solving the unit current equation has drop equal to the
sharp two-vertex resistance. Precisely: for symmetric nonnegative A and such g,
(f i - f j)^2 <= (g i - g j) * energy f for every f (`PairControl`), and the energy of g equals
g i - g j. For a positive drop d, taking f = g gives d^2 <= r d for any valid constant r, so r must
be at least d. -/
theorem drop_control (sym : ∀ i j, A i j = A j i) (nn : ∀ i j, 0 ≤ A i j)
    {i j : I} {g : I → ℝ} (eq : ∀ k, lap A g k = delta i k - delta j k) :
    PairControl Prod.fst Prod.snd (weight A) i j (g i-g j) ∧
      energy Prod.fst Prod.snd (weight A) g = g i-g j := by
  -- The energy of g is form(g, g) = g i - g j by `dual` applied with f = g.
  have eg : energy Prod.fst Prod.snd (weight A) g = g i-g j := by
    rw [← dual sym eq g]
    simp only [energy,form,sq,mul_assoc]
  refine ⟨fun f => ?_,eg⟩
  -- Cauchy-Schwarz: (f i - f j)^2 = form(f, g)^2 <= energy f * energy g = energy f * (g i - g j).
  have h := form_sq nn f g
  rw [dual sym eq,eg,mul_comm] at h
  exact h

/-- The potential drop table of a kernel G: with g = G i - G j, drop G i j = g i - g j
= (G i i - G j i) - (G i j - G j j). If both rows satisfy the point-source equation with the same
background, g solves the unit current equation from i to j. -/
def drop (G : I → I → ℝ) (i j : I) := (G i i-G j i)-(G i j-G j j)

omit [DecidableEq I] in
/-- The Laplacian is linear: lap A (f - g) = lap A f - lap A g. -/
theorem lap_sub (A : I → I → ℝ) (f g : I → ℝ) (k : I) :
    lap A (fun l => f l-g l) k = lap A f k - lap A g k := by
  unfold lap
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Certificate for the resistance diameter. Assume A is symmetric and nonnegative. Let each row
G i satisfy lap A (G i) k = delta i k - c for all k, with the same background c for every row
(a point source with a uniform background). If every drop is at most R,
some drop equals R, and R > 0, then for every r, "(h i - h j)^2 <= r * energy h for all potentials h
and all pairs i, j" (`Controls`) holds exactly when R <= r. -/
theorem controls_iff (sym : ∀ i j, A i j = A j i) (nn : ∀ i j, 0 ≤ A i j)
    {G : I → I → ℝ} {c R : ℝ} (hG : ∀ i k, lap A (G i) k = delta i k-c)
    (bound : ∀ i j, drop G i j ≤ R) (hit : ∃ i j, drop G i j = R) (pos : 0 < R)
    (r : ℝ) : Controls Prod.fst Prod.snd (weight A) r ↔ R ≤ r := by
  -- g i j = G i - G j solves the unit current equation, since the constant c cancels.
  let g := fun i j k => G i k-G j k
  have h (i j k : I) : lap A (g i j) k = delta i k-delta j k := by
    rw [show g i j = (fun l => G i l-G j l) from rfl,lap_sub,hG,hG]
    ring
  constructor
  -- If r works for every h, test it on h = g i j for a pair attaining the maximal drop R. The
  -- energy is R and the squared gap is R^2, so R^2 <= r R, hence R <= r since R > 0.
  · obtain ⟨i,j,eq⟩ := hit
    intro cert
    have ht := cert (g i j) i j
    have ee := (drop_control sym nn (h i j)).2
    change g i j i - g i j j = R at eq
    rw [ee,eq,sq] at ht
    exact le_of_mul_le_mul_right ht pos
  -- Conversely if R <= r, the pair bound of `drop_control` has constant drop G i j <= R <= r, and
  -- multiplying by the nonnegative energy keeps the inequality.
  · intro hr f i j
    exact ((drop_control sym nn (h i j)).1 f).trans
      (mul_le_mul_of_nonneg_right ((bound i j).trans hr)
        (Discovery.Entropy.energy_nonneg _ _ (weight_nn nn) f))

omit [DecidableEq I] in
/-- Entropy-rate sharpness from a resistance certificate. Assume nonnegative conductances, R > 0, and
that r controls the network exactly when R <= r. If the test admits every full-support experiment
within some radius rho > 0 of the constant density 1, then over normalized experiments passing the
test with H > 0 the infimum of D/H (dissipation over entropy) is exactly 8/R and no quotient attains
it. The proof feeds the diameter statement into the abstract sharpness lemma
`rate_lemma`. -/
theorem rate_of_controls (nn : ∀ i j, 0 ≤ A i j) {R ρ : ℝ} (rp : 0 < R)
    (crit : ∀ r, Controls Prod.fst Prod.snd (weight A) r ↔ R ≤ r)
    {test : (I → ℝ) → (I → Pos) → Prop} (hr : 0 < ρ)
    (incl : ∀ p u, (∀ k, 0 < p k) → Discovery.Entropy.Near ρ u → test p u) :
    Discovery.Entropy.StrictInf (Discovery.Entropy.rates Prod.fst Prod.snd (weight A) test) (8/R) := by
  unfold Discovery.Entropy.rates
  have hw := weight_nn nn
  refine Discovery.Entropy.rate_lemma rp ?_ ?_ ?_
  -- Dissipation is nonnegative for nonnegative weights.
  · exact fun x => Discovery.Entropy.prod_nonneg _ _ hw x.2
  -- Strict bound 8 H < R D when H > 0: `uniform_upper` gives 8 H <= R D with equality only if H = 0,
  -- using that R itself controls the network.
  · intro x m p
    obtain ⟨ub,eq⟩ := Discovery.Entropy.uniform_upper hw rp.le ((crit _).mpr le_rfl) m.1
    exact ub.lt_of_ne fun e => p.ne' (eq e)
  -- Necessity: any constant d valid for all experiments passing the test is a valid local certificate
  -- (`local_positive_iff`), hence d controls the network and so R <= d by the criterion.
  · intro d hd H
    exact (crit d).mp ((Discovery.Entropy.local_positive_iff _ _ hw hd hr).mp fun p u pos norm small =>
      H (p,u) ⟨norm,incl p u pos small⟩)
end Discovery.Green
