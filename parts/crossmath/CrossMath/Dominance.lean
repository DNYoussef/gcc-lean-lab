import CrossMath.Frequency
import GrossmanKatz.Averages

/-!
# Why the FCC exponent tends to two

The local slope is a weighted mean. The large-scale secant from a fixed
origin has a second proof via the Maslov limit. No statistical fitting.
-/
noncomputable section
namespace CrossMath.Dominance
open GK Real Filter Topology Frequency

variable {ι : Type*} {s : Finset ι}

def term (c p : ℝ) (x : Pos) : ℝ := exp (c + p * log x.val)

def mixture (hs : s.Nonempty) (c p : ι → ℝ) (x : Pos) : Pos :=
  ⟨∑ i ∈ s, term (c i) (p i) x, Finset.sum_pos (fun _ _ => exp_pos _) hs⟩

/-- The individual contributions, not just their coefficients, weight the exponents. -/
theorem mixture_hasD (hs : s.Nonempty) (c p : ι → ℝ) (a : Pos) :
    HasD geometric geometric (mixture hs c p)
      (geometric (GK.Means.weighted classical s (fun i => term (c i) (p i) a) p)) a := by
  let f (i : ι) := fun t : ℝ => exp (c i + p i * t)
  let t := log a.val
  have hf (i : ι) (_hi : i ∈ s) : HasDerivAt (f i) (f i t * p i) t := by
    simpa [f] using (((hasDerivAt_id' t).const_mul (p i)).const_add (c i)).exp
  have hd := HasDerivAt.fun_sum hf
  have hn : 0 < ∑ i ∈ s, f i t := Finset.sum_pos (fun _ _ => exp_pos _) hs
  rw [HasD, Equiv.symm_apply_apply]
  unfold GK.coord
  simpa only [geometric_apply, geometric_symm, Real.log_exp, mixture,
    GK.Means.weighted, classical_apply, classical_symm, term, f, t] using hd.log hn.ne'

def offsets (b : Bool) : ℝ := if b then log 10 else log 2
def powers (b : Bool) : ℝ := if b then 2 else 0

theorem shell_as_mixture :
    onPos shell = mixture Finset.univ_nonempty offsets powers := by
  funext a
  apply Subtype.ext
  simp only [mixture, Fintype.sum_bool, term, offsets, powers, onPos, shell]
  simp [exp_add, exp_log (by norm_num : (0:ℝ) < 10), exp_log (by norm_num : (0:ℝ) < 2),
    two_mul, exp_log a.property, sq]

theorem shell_weighted (a : Pos) :
    elasticity a.val = GK.Means.weighted classical Finset.univ
      (fun i => term (offsets i) (powers i) a) powers := by
  have h := shell_hasD a
  rw [shell_as_mixture] at h
  exact geometric.injective (h.unique (mixture_hasD _ _ _ a))

theorem shell_soft {x : ℝ} (hx : 1 < x) :
    log (shell x).val / log x = Maslov.soft (log x)⁻¹
      (2 + (log x)⁻¹ * log 10) ((log x)⁻¹ * log 2) := by
  have hn := (log_pos hx).ne'
  have hp : 0 < x := zero_lt_one.trans hx
  rw [Maslov.soft, add_div, mul_div_cancel_left₀ _ (inv_ne_zero hn),
    mul_div_cancel_left₀ _ (inv_ne_zero hn), div_inv_eq_mul, exp_add,
    exp_log (by norm_num : (0:ℝ)<10), exp_log (by norm_num : (0:ℝ)<2),
    two_mul, exp_add, exp_log hp, div_eq_inv_mul]
  simp only [shell, sq, mul_comm]

/-- A direct use of the tropical limit on the integer sequence itself. -/
theorem shell_log_growth :
    Tendsto (fun n : ℕ => log (count n) / log n) atTop (𝓝 2) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := Maslov.limit_moving ((tendsto_const_nhds (x := (2:ℝ))).add
    (ht.mul_const (log 10))) (ht.mul_const (log 2))
  rw [zero_mul, add_zero, zero_mul, max_eq_left (by norm_num : (0:ℝ) ≤ 2)] at h
  have hm : Tendsto (fun n : ℕ => (log n)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine (h.comp hm).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [count, ← shell_lattice (zero_lt_one.trans hn), shell_soft (by exact_mod_cast hn)]
  rfl

end CrossMath.Dominance
