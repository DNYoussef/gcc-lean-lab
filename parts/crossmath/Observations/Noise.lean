import Synergetics.VacancyHistory
import GKRelatives.TropicalPaths

/-!
# Identification under interval uncertainty

An instrument reporting a nonnegative prediction x may return any real in
[x - (a + r*x), x + (a + r*x)]. Each coordinate has its own interval.

Two predictions can share a reading exactly when their closed intervals meet [HolzlEtAl2017].
For a nonnegative reference value, `fits` uses the finite-value tolerance convention in
[Numpy2017]. Each prediction has its own radius, so `criterion` adds the two radii. The estimate
in `mix` uses the triangle inequality for a finite sum [Holzl2017].

For one vacancy in the FCC truncated octahedron, the data are global counts of walks after
deletion. We identify the sorted absolute coordinates of the missing site. Compare the walk
decomposition in Lemma 2.4 of [FuhlbruckEtAl2024]. Their hypothesis is isomorphism of the
deleted graphs. Here the imported first-difference identity gives a gap of at least two in some
count. Under absolute errors below one walk, `robust_depth` recovers the exact depth, the
integer part of three halves of the scale. The depth is sharp in this error range. The largest
possible error radius is a separate question.

For a different observation model, `best_of_soft` compares two smoothed path scores. Compare the
log-sum-exp bound in [BlanchardEtAl2019] and the dynamic program in [MenschBlondel2018]. Both
measurements can err. Only the lower bound for the winning score needs the smoothing allowance.

References
[Numpy2017] NumPy developers, numpy.isclose, NumPy 1.13 Manual, 2017.
[HolzlEtAl2017] J. Holzl, M. Carneiro, P. Massot, Y. Kudryashov and R. Degenne,
Mathlib.Order.Interval.Set.Basic, Mathlib4, file copyright year, 2017.
[Holzl2017] J. Holzl, Mathlib.Algebra.Order.BigOperators.Group.Finset, Mathlib4, file copyright
year, 2017.
[FuhlbruckEtAl2024] F. Fuhlbruck, J. Kobler, O. Verbitsky and M. Zhukovskii, Gathering
Information about a Graph by Counting Walks from a Single Vertex, preprint v2, 2024,
arXiv:2409.03690.
[BlanchardEtAl2019] P. Blanchard, D. J. Higham and N. J. Higham, Accurate Computation of the
Log-Sum-Exp and Softmax Functions, preprint v1, 2019, arXiv:1909.03469.
[MenschBlondel2018] A. Mensch and M. Blondel, Differentiable Dynamic Programming for Structured
Prediction and Attention, PMLR 80, 3462-3471, 2018.
-/
noncomputable section
namespace Observations.Noise
open Finset Synergetics Synergetics.FCC Synergetics.Vacancy

/-- A report differs from the prediction by at most the absolute allowance plus a fraction of
the prediction. -/
def fits (a r x z : ℝ) := |z - x| ≤ a + r*x
/-- A single real report is compatible with both predictions. -/
def overlap (a r x y : ℝ) := ∃ z, fits a r x z ∧ fits a r y z

/-- For nonnegative budgets and predictions, a common report exists exactly when the centers
differ by at most the sum of the two radii. -/
theorem criterion {a r x y : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    overlap a r x y ↔ |x-y| ≤ 2*a+r*(x+y) := by
  have hx' := mul_nonneg hr hx
  have hy' := mul_nonneg hr hy
  simp only [overlap,fits,abs_le]
  constructor
  · rintro ⟨z,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    -- Use the larger lower endpoint. The distance bound puts this value below or at both upper
    -- endpoints.
    refine ⟨max (x-(a+r*x)) (y-(a+r*y)), ?_⟩
    rcases le_total (x-(a+r*x)) (y-(a+r*y)) with h | h
    · rw [max_eq_right h]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · rw [max_eq_left h]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

/-- Separation needs a strict inequality because the intervals include both endpoints. -/
theorem separate {a r x y : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ¬ overlap a r x y ↔ 2*a+r*(x+y) < |x-y| := by
  rw [criterion ha hr hx hy,not_le]

variable {ι : Type*}

/-- If two histories share admissible observations, nonnegative mixing
with the propagated absolute error budget still admits a common report. -/
theorem mix (s : Finset ι) (a r : ℝ) (w x y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ho : ∀ i ∈ s, overlap a r (x i) (y i)) :
    overlap ((∑ i ∈ s, w i)*a) r (∑ i ∈ s, w i*x i) (∑ i ∈ s, w i*y i) := by
  classical
  unfold overlap at ho
  -- Pick one common reading per input. The same weighted sum of readings must work for either
  -- history.
  choose! z hz using ho
  have aux (u : ι → ℝ) (hu : ∀ i ∈ s, fits a r (u i) (z i)) :
      fits ((∑ i ∈ s, w i)*a) r (∑ i ∈ s, w i*u i) (∑ i ∈ s, w i*z i) := by
    unfold fits
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    -- Nonnegative weights let the absolute allowance grow with their sum while preserving the
    -- relative factor.
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw i hi)]
    calc
      _ ≤ w i * (a + r * u i) := mul_le_mul_of_nonneg_left (hu i hi) (hw i hi)
      _ = _ := by ring
  exact ⟨_,aux x (fun i hi => (hz i hi).1),aux y (fun i hi => (hz i hi).2)⟩

/-- With relative errors alone this holds for any nonnegative weight scale. -/
theorem relative_mix (s : Finset ι) (r : ℝ) (w x y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ho : ∀ i ∈ s, overlap 0 r (x i) (y i)) :
    overlap 0 r (∑ i ∈ s, w i*x i) (∑ i ∈ s, w i*y i) := by
  simpa only [mul_zero] using mix s 0 r w x y hw ho

/-- One step of the exact FCC history proof can distinguish any two
different single-vacancy keys by at least two whole walks. -/
theorem gap {m : ℕ} (hm : 0 < m) {p q : FCC.Point} (hp : Inside m p)
    (hq : Inside m q) (ne : key p ≠ key q) :
    ∃ t ≤ depth m, deleted m p t + 2 ≤ deleted m q t ∨ deleted m q t + 2 ≤ deleted m p t := by
  classical
  have ex : ∃ t, t ≤ depth m ∧ walks m t p ≠ walks m t q := by
    by_contra! h
    exact ne ((history_iff_key hm hp hq).mp h)
  -- Find the earliest discrepancy of rooted counts in the intact graph.
  have he := Nat.find_spec ex
  have prev : ∀ i < Nat.find ex, walks m i p = walks m i q := by
    intro i hi
    by_contra hn
    exact Nat.find_min ex hi ⟨le_trans hi.le he.1,hn⟩
  -- The imported identity doubles the magnitude of this integer discrepancy when the totals
  -- after deletion are compared.
  have h := first_difference hm hp hq prev he.2
  refine ⟨_, he.1, ?_⟩
  omega

/-- If every pair of deletion histories sharing reports through time n has the same sorted
absolute coordinates, the key is identifiable. -/
def identifies (m n : ℕ) (a : ℝ) : Prop :=
  ∀ p q, Inside m p → Inside m q →
    (∀ t ≤ n, overlap a 0 (deleted m p t) (deleted m q t)) → key p = key q

/-- At every positive natural scale the single-deletion depth is unchanged when each
count has an absolute error allowance of less than one walk. -/
theorem robust_depth {m : ℕ} (hm : 0 < m) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    identifies m n a ↔ depth m ≤ n := by
  constructor
  · intro hi
    -- Exact coincidences admit common reports for every nonnegative error allowance, so the
    -- exact depth is necessary.
    apply (deletion_threshold hm n).mp
    intro p q hp hq hx
    apply hi _ _ hp hq
    intro t ht
    rw [hx t ht]
    exact ⟨(deleted m q t : ℝ),by simp [fits, ha],by simp [fits,ha]⟩
  · intro hn p q hp hq ho
    apply Classical.byContradiction
    intro he
    -- At a separating time the deleted totals differ by at least two. Overlap would bound this
    -- difference strictly below two.
    obtain ⟨t,ht,hd⟩ := gap hm hp hq he
    have h := (criterion ha le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp
      (ho t (le_trans ht hn))
    rw [abs_le] at h
    rcases hd with hd | hd
    · have u : (deleted m p t : ℝ) + 2 ≤ deleted m q t := by exact_mod_cast hd
      linarith
    · have u : (deleted m q t : ℝ) + 2 ≤ deleted m p t := by exact_mod_cast hd
      linarith

/-- The smoothed best score cannot underestimate the best score. Only the lower bound
at the winner i needs the smoothing allowance.
Both numerical readouts may have absolute error e. -/
theorem best_of_soft [Fintype ι] [Nonempty ι] (w : ι → ι → ℝ) (v : ι → ℝ)
    {h : ℝ} (hh : 0 < h) (n : ℕ) (i j : ι) (z : ι → ℝ) (e : ℝ)
    (hi : |z i - GK.Maslov.soft w v h n i| ≤ e)
    (hj : |z j - GK.Maslov.soft w v h n j| ≤ e)
    (margin : z j + 2*e + n*(h*Real.log (Fintype.card ι)) < z i) :
    GK.Maslov.best w v n j < GK.Maslov.best w v n i := by
  -- Deduct one measurement error and the smoothing allowance from the reading at i. Add one
  -- measurement error to the reading at j.
  have ci := (GK.Maslov.path_bounds w v hh n i).2
  have cj := (GK.Maslov.path_bounds w v hh n j).1
  linarith [(abs_le.mp hi).2,(abs_le.mp hj).1]

end Observations.Noise
