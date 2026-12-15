import Synergetics.VacancyHistory
import GKRelatives.TropicalPaths

/-!
# Identification under interval uncertainty

An instrument reporting a nonnegative prediction x may return any real in
[x - (a + r*x), x + (a + r*x)]. Each coordinate has its own interval.
-/
noncomputable section
namespace Observations.Noise
open Finset Synergetics Synergetics.FCC Synergetics.Vacancy

def fits (a r x z : ℝ) := |z - x| ≤ a + r*x
def overlap (a r x y : ℝ) := ∃ z, fits a r x z ∧ fits a r y z

theorem criterion {a r x y : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    overlap a r x y ↔ |x-y| ≤ 2*a+r*(x+y) := by
  have hx' := mul_nonneg hr hx
  have hy' := mul_nonneg hr hy
  simp only [overlap,fits,abs_le]
  constructor
  · rintro ⟨z,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨max (x-(a+r*x)) (y-(a+r*y)), ?_⟩
    rcases le_total (x-(a+r*x)) (y-(a+r*y)) with h | h
    · rw [max_eq_right h]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · rw [max_eq_left h]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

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
  choose! z hz using ho
  have aux (u : ι → ℝ) (hu : ∀ i ∈ s, fits a r (u i) (z i)) :
      fits ((∑ i ∈ s, w i)*a) r (∑ i ∈ s, w i*u i) (∑ i ∈ s, w i*z i) := by
    unfold fits
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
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
  have he := Nat.find_spec ex
  have prev : ∀ i < Nat.find ex, walks m i p = walks m i q := by
    intro i hi
    by_contra hn
    exact Nat.find_min ex hi ⟨le_trans hi.le he.1,hn⟩
  have h := first_difference hm hp hq prev he.2
  refine ⟨_, he.1, ?_⟩
  omega

def identifies (m n : ℕ) (a : ℝ) : Prop :=
  ∀ p q, Inside m p → Inside m q →
    (∀ t ≤ n, overlap a 0 (deleted m p t) (deleted m q t)) → key p = key q

/-- The all-scale single-deletion depth is unchanged under an independent
absolute error strictly smaller than one walk in every recorded count. -/
theorem robust_depth {m : ℕ} (hm : 0 < m) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    identifies m n a ↔ depth m ≤ n := by
  constructor
  · intro hi
    apply (deletion_threshold hm n).mp
    intro p q hp hq hx
    apply hi _ _ hp hq
    intro t ht
    rw [hx t ht]
    exact ⟨(deleted m q t : ℝ),by simp [fits, ha],by simp [fits,ha]⟩
  · intro hn p q hp hq ho
    apply Classical.byContradiction
    intro he
    obtain ⟨t,ht,hd⟩ := gap hm hp hq he
    have h := (criterion ha le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp
      (ho t (le_trans ht hn))
    rw [abs_le] at h
    rcases hd with hd | hd
    · have u : (deleted m p t : ℝ) + 2 ≤ deleted m q t := by exact_mod_cast hd
      linarith
    · have u : (deleted m q t : ℝ) + 2 ≤ deleted m p t := by exact_mod_cast hd
      linarith

/-- One-sided soft-max bias affects only the competitor in this comparison.
Both numerical readouts may have absolute error e. -/
theorem best_of_soft [Fintype ι] [Nonempty ι] (w : ι → ι → ℝ) (v : ι → ℝ)
    {h : ℝ} (hh : 0 < h) (n : ℕ) (i j : ι) (z : ι → ℝ) (e : ℝ)
    (hi : |z i - GK.Maslov.soft w v h n i| ≤ e)
    (hj : |z j - GK.Maslov.soft w v h n j| ≤ e)
    (margin : z j + 2*e + n*(h*Real.log (Fintype.card ι)) < z i) :
    GK.Maslov.best w v n j < GK.Maslov.best w v n i := by
  have ci := (GK.Maslov.path_bounds w v hh n i).2
  have cj := (GK.Maslov.path_bounds w v hh n j).1
  linarith [(abs_le.mp hi).2,(abs_le.mp hj).1]

end Observations.Noise
