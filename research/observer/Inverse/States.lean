import Inverse.Phase
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Three unit states with a freely variable oriented triangle phase. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Phase

-- A common scalar of squared norm 1/2 avoids any choice of square root.
private def c : Complex := (1 + Complex.I) / 2

private theorem c_sq : star c * c = 1 / 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have h : Complex.normSq c = 1/2 := by
    unfold c
    rw [Complex.normSq_div, Complex.normSq_ofNat, Complex.normSq_apply]
    norm_num
  rw [h]
  norm_num

def states (z : Complex) (i : Fin 3) : EuclideanSpace Complex (Fin 3) :=
  HSMul.hSMul c (WithLp.toLp 2 (![![1, 0, z], ![1, 1, 0], ![0, 1, 1]] i))

private theorem entry (z : Complex) (i j : Fin 3) :
    gram (states z) i j =
      (1 / 2 : Complex) *
        (![![1 + z * star z, 1, star z], ![1, 2, 1], ![z, 1, 2]] i j) := by
  unfold gram states
  rw [inner_smul_left, inner_smul_right, <- mul_assoc, <- Complex.star_def, c_sq,
      PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, RCLike.inner_apply, Complex.star_def]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem states_triangle (z : Complex) :
    gram (states z) 0 1 * gram (states z) 1 2 * gram (states z) 2 0 = z / 8 := by
  rw [entry, entry, entry]
  change (1/2 * 1 : Complex) * (1/2 * 1) * (1/2 * z) = z/8
  ring

variable {z : Complex}

theorem states_norm (hz : Complex.normSq z = 1) (i : Fin 3) :
    Norm.norm (states z i) = 1 := by
  have h : gram (states z) i i = 1 := by
    rw [entry, Complex.star_def, Complex.mul_conj, hz]
    fin_cases i <;> norm_num
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_right (ne_of_gt (lt_of_lt_of_le neg_one_lt_zero (norm_nonneg _)))
  rw [<- @inner_self_eq_norm_sq Complex _ _ _ _, show Inner.inner Complex
      (states z i) (states z i) = 1 from h, RCLike.one_re, one_pow]

theorem states_probability (hz : Complex.normSq z = 1) (i j : Fin 3) :
    Complex.normSq (gram (states z) i j) = if i = j then 1 else 1/4 := by
  by_cases h : i = j
  . subst j
    rw [(gram_normalized (states_norm hz)).1, Complex.normSq_one, if_pos rfl]
  rw [entry, if_neg h, Complex.normSq_mul, Complex.normSq_div, Complex.normSq_ofNat]
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | norm_num [Complex.star_def, Complex.normSq_conj, hz]

theorem states_magnitude (hz : Complex.normSq z = 1) {i j : Fin 3} (h : Ne i j) :
    Norm.norm (gram (states z) i j) = 1/2 := by
  have hs := states_probability hz i j
  rw [Complex.normSq_eq_norm_sq, if_neg h] at hs
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_right
    (ne_of_gt (lt_of_lt_of_le (by norm_num : -(1/2 : Real) < 0) (norm_nonneg _)))
  rw [hs]
  norm_num


end Observer.Phase
