import CrossMath.Forms
import Mathlib.Data.Set.Card

/-! # The entire real phase diagram for the elementary cusp potential -/
/-!
A critical point of the quartic is a real root of its cubic derivative. The count in
`cusp_phase` treats a repeated root as one point. There are three points when four times the
cube of the quadratic parameter plus twenty-seven times the square of the linear parameter is
negative. There is one when it is positive. On the boundary there are two, except at the origin
where the three roots agree.

Propositions 0.6.9 and 0.6.10 of [HubbardHubbard1999] use the same sign convention and study
repeated roots and extrema of the cubic. Here `factors` removes one real root and completes the
square. The remaining quadratic then determines both the count and which roots might coincide.
These counts alone do not classify stability.

References
[HubbardHubbard1999] J. H. Hubbard and B. B. Hubbard, Vector Calculus, Linear Algebra, and
Differential Forms, A Unified Approach, Prentice Hall, 1999, isbn:9780136574460.
-/
noncomputable section
namespace CrossMath.Thom

/-- The set of real inputs where the potential has zero derivative. -/
def critical (a b : ℝ) := {x | deriv (cusp a b) x = 0}

/-- The derivative formula makes membership a test on a monic cubic without a quadratic term. -/
theorem critical_iff (a b x : ℝ) : x ∈ critical a b ↔ x^3+a*x+b = 0 := by
  simp [critical,cusp_deriv]

/-- Every real cubic with nonzero leading term has a real root, giving a starting critical
point. -/
theorem critical_exists (a b : ℝ) : ∃ r, r ∈ critical a b := by
  -- The coefficient of the cubic term is one, so the general real root theorem applies.
  obtain ⟨r,hr⟩ := cubic_root b a 0 1 one_ne_zero
  exact ⟨r,(critical_iff _ _ _).mpr (by linarith)⟩

/-- Use a known root to eliminate the constant and reduce the search to one squared expression. -/
theorem factors {a b r : ℝ} (hr : r ∈ critical a b) :
    4*a^3+27*b^2 = (3*r^2+a)^2*(3*r^2+4*a) ∧
    ∀ x, x ∈ critical a b ↔ x = r ∨ (2*x+r)^2 = -(3*r^2+4*a) := by
  rw [critical_iff] at hr
  -- Express the linear parameter in terms of the chosen root and the quadratic parameter.
  have h : b = -(r^3+a*r) := by linarith
  constructor
  -- Substitution factors the sign test into a square and a remaining factor.
  · rw [h]; ring
  intro x
  rw [critical_iff, h]
  -- Multiplying by four removes fractions when completing the square in the quadratic factor.
  have e : 4*(x^3+a*x + -(r^3+a*r)) =
      (x-r)*((2*x+r)^2 + (3*r^2+4*a)) := by ring
  -- A zero product gives either the known root or the new square equation.
  rw [← sub_eq_zero (a := x) (b := r), ← add_eq_zero_iff_eq_neg, ← mul_eq_zero, ← e]
  norm_num

/-- A positive sign forces the residual squared expression to have a negative target. -/
theorem cusp_one {a b : ℝ} (h : 0 < 4*a^3+27*b^2) :
    (critical a b).ncard = 1 := by
  obtain ⟨r,hr⟩ := critical_exists a b
  obtain ⟨e,hx⟩ := factors hr
  rw [e] at h
  -- The square factor cannot make a nonpositive factor produce a positive product.
  have hp : 0 < 3*r^2 + 4*a := by
    by_contra! hh
    exact (not_le.mpr h) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh)
  -- A real square cannot equal a negative number. This leaves just the chosen point.
  have eq : critical a b = {r} := by
    ext x
    rw [hx,Set.mem_singleton_iff,or_iff_left]
    nlinarith [sq_nonneg (2*x+r)]
  rw [eq,Set.ncard_singleton]

/-- A negative sign gives two square root choices, both distinct from the known root. -/
theorem cusp_three {a b : ℝ} (h : 4*a^3+27*b^2 < 0) :
    (critical a b).ncard = 3 := by
  obtain ⟨r,hr⟩ := critical_exists a b
  obtain ⟨e,hx⟩ := factors hr
  rw [e] at h
  -- A negative product requires both a nonzero square and a negative remaining factor.
  have hn : 3*r^2+a ≠ 0 := by intro hc; rw [hc] at h; norm_num at h
  have hp : 0 < -(3*r^2+4*a) := by
    by_contra! hh
    exact not_le.mpr h (mul_nonneg (sq_nonneg _) (by linarith))
  -- Take the positive square root so the two possible signs are distinct.
  let d := Real.sqrt (-(3*r^2+4*a))
  have hd : d^2 = -(3*r^2+4*a) := Real.sq_sqrt hp.le
  have hdpos : 0 < d := Real.sqrt_pos.mpr hp
  -- Solve each linear equation for the other two candidates.
  have eq : critical a b = {r,(d-r)/2,(-d-r)/2} := by
    ext x
    rw [hx,← hd,sq_eq_sq_iff_eq_or_eq_neg,Set.mem_insert_iff,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    exact or_congr_right $ or_congr (by constructor <;> intro hh <;> linarith)
      (by constructor <;> intro hh <;> linarith)
  -- Coincidence with the chosen root would make the square factor in the sign test vanish.
  have ht : r ∉ ({(d-r)/2,(-d-r)/2} : Set ℝ) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (h1|h1)
    · have hh : d = 3*r := by linarith
      rw [hh] at hd
      apply hn; linarith
    · have hh : d = -3*r := by linarith
      rw [hh] at hd
      apply hn; linarith
  -- The two added points differ because the square root is positive.
  rw [eq,Set.ncard_insert_of_notMem ht, Set.ncard_pair (by linarith)]

/-- Away from the origin, a repeated root and its negative double give two different points. -/
theorem cusp_on_fold {a b : ℝ} (h : 4*a^3+27*b^2 = 0) (ne : a ≠ 0 ∨ b ≠ 0) :
    (critical a b).ncard = 2 := by
  -- The boundary supplies a common zero of the first and second derivatives.
  obtain ⟨r,hr,h2⟩ := (cusp_discriminant a b).mpr h
  rw [cusp_deriv2] at h2
  rw [cusp_deriv] at hr
  dsimp only at h2 hr
  -- Solving those equations expresses both parameters in terms of that point.
  have ha : a = -3*r^2 := by linarith
  have hb : b = 2*r^3 := by rw [ha] at hr; linarith
  -- A zero point would force both parameters to vanish.
  have hn : r ≠ 0 := by intro e; simp [ha,hb,e] at ne
  -- The cubic now factors into a squared linear factor and a different linear factor.
  have eq : critical a b = {r,-2*r} := by
    ext x
    rw [critical_iff,ha,hb,show x^3 + -3*r^2*x + 2*r^3 = (x-r)^2*(x- -2*r) by ring]
    simp [sub_eq_zero,add_eq_zero_iff_eq_neg]
  rw [eq,Set.ncard_pair (by intro e; apply hn; linarith)]

/-- Split by sign and separate the point where the two branches of the fold meet. -/
theorem cusp_phase (a b : ℝ) :
    (critical a b).ncard = if 4*a^3+27*b^2 < 0 then 3
      else if 4*a^3+27*b^2 = 0 ∧ (a ≠ 0 ∨ b ≠ 0) then 2 else 1 := by
  -- The strict negative case and the nonzero boundary already have exact counts.
  split
  · exact cusp_three (by assumption)
  split
  · rename_i h
    exact cusp_on_fold h.1 h.2
  rename_i h g
  -- The remaining possibilities are a positive sign and the origin.
  rcases lt_or_eq_of_le (le_of_not_gt h) with hp|he
  · exact cusp_one hp
  -- At the origin the derivative is a pure cube with only zero as a root.
  have ne : ¬ (a ≠ 0 ∨ b ≠ 0) := fun e => g ⟨he.symm,e⟩
  push_neg at ne
  rw [ne.1,ne.2,show critical 0 0 = {0} by ext x; simp [critical_iff],Set.ncard_singleton]

end CrossMath.Thom
