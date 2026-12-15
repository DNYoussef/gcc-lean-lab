import CrossMath.Forms
import Mathlib.Data.Set.Card

/-! # The entire real phase diagram for the elementary cusp potential -/
noncomputable section
namespace CrossMath.Thom

def critical (a b : ℝ) := {x | deriv (cusp a b) x = 0}

theorem critical_iff (a b x : ℝ) : x ∈ critical a b ↔ x^3+a*x+b = 0 := by
  simp [critical,cusp_deriv]

theorem critical_exists (a b : ℝ) : ∃ r, r ∈ critical a b := by
  obtain ⟨r,hr⟩ := cubic_root b a 0 1 one_ne_zero
  exact ⟨r,(critical_iff _ _ _).mpr (by linarith)⟩

theorem factors {a b r : ℝ} (hr : r ∈ critical a b) :
    4*a^3+27*b^2 = (3*r^2+a)^2*(3*r^2+4*a) ∧
    ∀ x, x ∈ critical a b ↔ x = r ∨ (2*x+r)^2 = -(3*r^2+4*a) := by
  rw [critical_iff] at hr
  have h : b = -(r^3+a*r) := by linarith
  constructor
  · rw [h]; ring
  intro x
  rw [critical_iff, h]
  have e : 4*(x^3+a*x + -(r^3+a*r)) =
      (x-r)*((2*x+r)^2 + (3*r^2+4*a)) := by ring
  rw [← sub_eq_zero (a := x) (b := r), ← add_eq_zero_iff_eq_neg, ← mul_eq_zero, ← e]
  norm_num

theorem cusp_one {a b : ℝ} (h : 0 < 4*a^3+27*b^2) :
    (critical a b).ncard = 1 := by
  obtain ⟨r,hr⟩ := critical_exists a b
  obtain ⟨e,hx⟩ := factors hr
  rw [e] at h
  have hp : 0 < 3*r^2 + 4*a := by
    by_contra! hh
    exact (not_le.mpr h) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh)
  have eq : critical a b = {r} := by
    ext x
    rw [hx,Set.mem_singleton_iff,or_iff_left]
    nlinarith [sq_nonneg (2*x+r)]
  rw [eq,Set.ncard_singleton]

theorem cusp_three {a b : ℝ} (h : 4*a^3+27*b^2 < 0) :
    (critical a b).ncard = 3 := by
  obtain ⟨r,hr⟩ := critical_exists a b
  obtain ⟨e,hx⟩ := factors hr
  rw [e] at h
  have hn : 3*r^2+a ≠ 0 := by intro hc; rw [hc] at h; norm_num at h
  have hp : 0 < -(3*r^2+4*a) := by
    by_contra! hh
    exact not_le.mpr h (mul_nonneg (sq_nonneg _) (by linarith))
  let d := Real.sqrt (-(3*r^2+4*a))
  have hd : d^2 = -(3*r^2+4*a) := Real.sq_sqrt hp.le
  have hdpos : 0 < d := Real.sqrt_pos.mpr hp
  have eq : critical a b = {r,(d-r)/2,(-d-r)/2} := by
    ext x
    rw [hx,← hd,sq_eq_sq_iff_eq_or_eq_neg,Set.mem_insert_iff,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    exact or_congr_right $ or_congr (by constructor <;> intro hh <;> linarith)
      (by constructor <;> intro hh <;> linarith)
  have ht : r ∉ ({(d-r)/2,(-d-r)/2} : Set ℝ) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (h1|h1)
    · have hh : d = 3*r := by linarith
      rw [hh] at hd
      apply hn; linarith
    · have hh : d = -3*r := by linarith
      rw [hh] at hd
      apply hn; linarith
  rw [eq,Set.ncard_insert_of_notMem ht, Set.ncard_pair (by linarith)]

theorem cusp_on_fold {a b : ℝ} (h : 4*a^3+27*b^2 = 0) (ne : a ≠ 0 ∨ b ≠ 0) :
    (critical a b).ncard = 2 := by
  obtain ⟨r,hr,h2⟩ := (cusp_discriminant a b).mpr h
  rw [cusp_deriv2] at h2
  rw [cusp_deriv] at hr
  dsimp only at h2 hr
  have ha : a = -3*r^2 := by linarith
  have hb : b = 2*r^3 := by rw [ha] at hr; linarith
  have hn : r ≠ 0 := by intro e; simp [ha,hb,e] at ne
  have eq : critical a b = {r,-2*r} := by
    ext x
    rw [critical_iff,ha,hb,show x^3 + -3*r^2*x + 2*r^3 = (x-r)^2*(x- -2*r) by ring]
    simp [sub_eq_zero,add_eq_zero_iff_eq_neg]
  rw [eq,Set.ncard_pair (by intro e; apply hn; linarith)]

theorem cusp_phase (a b : ℝ) :
    (critical a b).ncard = if 4*a^3+27*b^2 < 0 then 3
      else if 4*a^3+27*b^2 = 0 ∧ (a ≠ 0 ∨ b ≠ 0) then 2 else 1 := by
  split
  · exact cusp_three (by assumption)
  split
  · rename_i h
    exact cusp_on_fold h.1 h.2
  rename_i h g
  rcases lt_or_eq_of_le (le_of_not_gt h) with hp|he
  · exact cusp_one hp
  have ne : ¬ (a ≠ 0 ∨ b ≠ 0) := fun e => g ⟨he.symm,e⟩
  push_neg at ne
  rw [ne.1,ne.2,show critical 0 0 = {0} by ext x; simp [critical_iff],Set.ncard_singleton]

end CrossMath.Thom
