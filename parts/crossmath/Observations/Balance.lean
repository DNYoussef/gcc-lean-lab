import Observations.Spectrum
import Observations.Asymptotic

/-!
# Competition between shell growth, brace cost and loss of sensitivity

The statistic is the log of the product of one plus the weighted gains.
The weights are a modeling choice. The six gains are certified for the
Euclidean velocity metric and the half-squared-distance rate convention.
-/
noncomputable section
namespace Observations.Balance
open CrossMath Filter Topology Real Spectrum Asymptotic

def weight (a t : ℝ) := (Frequency.shell (exp t)).val * exp (-2*a*t)
def shape (b t : ℝ) := exp (-b*t)
def entry (a b : ℝ) (i : Fin 6) (t : ℝ) :=
  log (1 + weight a t * gain (shape b t) i)
def logVolume (a b t : ℝ) := ∑ i, entry a b i t

/-- Five regular directions and a sixth with a quadratic loss. -/
def boundary (a b : ℝ) := 5 * max 0 (2-2*a) + max 0 (2-2*a-2*b)

theorem lattice (a : ℝ) (n : ℕ) (hn : 0 < n) :
    weight a (log n) = Frequency.count n * exp (-2*a*log n) := by
  rw [weight, exp_log (by exact_mod_cast hn : (0:ℝ) < n), Frequency.shell_lattice hn]
  rfl

theorem split (a t : ℝ) : weight a t = exp ((2-2*a)*t) * (10 + 2*exp (-2*t)) := by
  unfold weight Frequency.shell
  dsimp
  rw [show (2-2*a)*t = t+t+ -2*a*t by ring,
    show -2*t = -(t+t) by ring, exp_neg, exp_add, exp_add]
  field_simp <;> ring

theorem common (a b t : ℝ) :
    weight a t * gain (shape b t) 0 =
      exp ((2-2*a-2*b)*t) * ((10 + 2*exp (-2*t)) * (128/den (shape b t) 0)) := by
  rw [split,gain,show num (shape b t) 0 = 128 * (shape b t)^2 by rfl,
    show (2-2*a-2*b)*t = (2-2*a)*t + (-b*t + -b*t) by ring,
    exp_add,exp_add,shape]
  ring

theorem shellTerm : Flat (fun t : ℝ => 10 + 2*exp (-2*t)) 10 := by
  simpa using (Flat.const 10).add ((Flat.const 2).mul (decay (by norm_num : (-2:ℝ) < 0)))

variable {b : ℝ}

theorem flatDen (hb : 0 < b) (j : Fin 6) :
    Flat (fun t => den (shape b t) j) (den 0 j) := by
  have h : Flat (shape b) 0 := decay (neg_lt_zero.mpr hb)
  have h0 := (((Flat.const 5).mul (h.mul h)).add ((Flat.const (-6)).mul h)).add (Flat.const 9)
  have h1 := (((Flat.const 5).mul (h.mul h)).add ((Flat.const 2).mul h)).add (Flat.const 17)
  fin_cases j
  · change Flat (fun t => 5*(shape b t)^2 - 6*shape b t + 9) (5*0^2-6*0+9)
    simpa only [pow_two,neg_mul,sub_eq_add_neg] using h0
  · exact Flat.const 1
  · exact Flat.const 1
  all_goals
    change Flat (fun t => 5*(shape b t)^2 + 2*shape b t + 17) (5*0^2+2*0+17)
    simpa only [pow_two] using h1

theorem flatNum (hb : 0 < b) (j : Fin 6) :
    Flat (fun t => num (shape b t) j) (num 0 j) := by
  have h : Flat (shape b) 0 := decay (neg_lt_zero.mpr hb)
  have h1 := h.add (Flat.const 1)
  fin_cases j
  · change Flat (fun t => 128*(shape b t)^2) (128*0^2)
    simpa only [pow_two] using (Flat.const 128).mul (h.mul h)
  · exact Flat.const 16
  · exact Flat.const 16
  all_goals
    change Flat (fun t => 96*(shape b t+1)^2) (96*(0+1)^2)
    simpa only [pow_two] using (Flat.const 96).mul (h1.mul h1)

theorem regular_pos (i : Fin 6) (hi : i ≠ 0) {x : ℝ} (hx : 0 ≤ x) : 0 < gain x i := by
  apply div_pos _ (den_pos x i)
  fin_cases i
  · exact (hi rfl).elim
  · exact (by norm_num : (0:ℝ) < 16)
  · exact (by norm_num : (0:ℝ) < 16)
  all_goals
    change 0 < 96 * (x+1)^2
    positivity

theorem collective (hb : 0 < b) (a : ℝ) :
    Trend (entry a b 0) (max 0 (2-2*a-2*b)) := by
  have h := shellTerm.mul ((Flat.const 128).div (flatDen hb 0) (den_pos _ _).ne'
    (fun t => (den_pos _ _).ne'))
  unfold entry
  simp only [common]
  apply factor h
  · exact mul_pos (by norm_num) (div_pos (by norm_num) (den_pos _ _))
  · intro t
    exact mul_pos (by positivity) (div_pos (by norm_num) (den_pos _ _))

theorem regular (hb : 0 < b) (a : ℝ) (i : Fin 6) (hi : i ≠ 0) :
    Trend (entry a b i) (max 0 (2-2*a)) := by
  have h := shellTerm.mul ((flatNum hb i).div (flatDen hb i) (den_pos _ _).ne'
    (fun t => (den_pos _ _).ne'))
  unfold entry
  simp only [split,mul_assoc,gain]
  apply factor h
  · exact mul_pos (by norm_num) (regular_pos i hi le_rfl)
  · intro t
    exact mul_pos (by positivity) (regular_pos i hi (exp_pos _).le)

theorem response (hb : 0 < b) (a : ℝ) : Trend (logVolume a b) (boundary a b) := by
  have h := (collective hb a).add ((regular hb a 1 (by decide)).add
    ((regular hb a 2 (by decide)).add ((regular hb a 3 (by decide)).add
    ((regular hb a 4 (by decide)).add (regular hb a 5 (by decide))))))
  unfold logVolume boundary
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [show 5 * max 0 (2-2*a) + max 0 (2-2*a-2*b) =
    max 0 (2-2*a-2*b) + (max 0 (2-2*a) + (max 0 (2-2*a) +
    (max 0 (2-2*a) + (max 0 (2-2*a) + max 0 (2-2*a))))) by ring]
  exact h

theorem limit (hb : 0 < b) (a : ℝ) :
    Tendsto (deriv (logVolume a b)) atTop (𝓝 (boundary a b)) :=
  (response hb a).limit

theorem uncharged (hb : 0 < b) :
    Tendsto (deriv (logVolume 0 b)) atTop (𝓝 (10 + Weak.peak b)) := by
  have h := limit hb 0
  norm_num [boundary,Weak.peak] at h ⊢
  exact h

/-- At balance the collective term stays finite. Its coefficient is
specific to the chosen Euclidean metric and units. -/
theorem critical (hb : 0 < b) {a : ℝ} (he : a+b=1) :
    Tendsto (fun t => weight a t * gain (shape b t) 0) atTop (𝓝 (1280/9)) := by
  have h := shellTerm.mul ((Flat.const 128).div (flatDen hb 0) (den_pos _ _).ne'
    (fun t => (den_pos _ _).ne'))
  simp_rw [common,show 2-2*a-2*b = 0 by linarith,zero_mul,exp_zero,one_mul]
  have e : 10 * (128/den 0 0) = 1280/9 := by
    change (10:ℝ)*(128/(5*0^2-6*0+9)) = 1280/9
    norm_num
  rw [← e]
  exact h.1

/-- These subsets index orthogonal modes, not brace labels. -/
def exponent (a b : ℝ) (i : Fin 6) : ℝ := if i = 0 then 2-2*a-2*b else 2-2*a
def score (a b : ℝ) (s : Finset (Fin 6)) := ∑ j ∈ s, exponent a b j

theorem highest (a b : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (score a b) = boundary a b := by
  have hid : ∑ i, max 0 (exponent a b i) = boundary a b := by
    norm_num [exponent,Fin.sum_univ_succ,boundary]
    ring
  rw [← hid]
  apply le_antisymm
  · apply Finset.sup'_le
    intro s _
    apply le_trans (Finset.sum_le_sum (s := s) (fun i _ => le_max_right 0 (exponent a b i)))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => le_max_left _ _)
  · let S := Finset.univ.filter fun i => 0 ≤ exponent a b i
    apply le_trans _ (Finset.le_sup' (score a b) (Finset.mem_univ S))
    unfold score S
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split
    · exact max_le ‹_› le_rfl
    · exact max_le le_rfl (le_of_not_ge ‹_›)

theorem agreement (hb : 0 < b) (a : ℝ) :
    Tendsto (deriv (logVolume a b)) atTop (𝓝 (boundary a b)) ∧
    Tendsto (Maslov.finiteSoft Finset.univ (score a b)) (𝓝[>] 0) (𝓝 (boundary a b)) := by
  refine ⟨limit hb a, ?_⟩
  rw [← highest]
  exact Maslov.finite_limit _ _

end Observations.Balance
