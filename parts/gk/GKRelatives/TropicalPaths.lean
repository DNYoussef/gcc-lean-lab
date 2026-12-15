import GKRelatives.Maslov
import Mathlib.Data.Matrix.Mul

/-!
# From weighted path sums to max-plus matrix powers

For a finite nonempty state space with finite edge scores, a length-n dynamic
program in log-sum-exp coordinates is an ordinary positive matrix power.
Replacing log-sum-exp by max gives a max-plus matrix power. The error grows
by at most temperature times log(state count) per step.
-/

noncomputable section
open Filter Topology Finset
open scoped Matrix
namespace GK.Maslov

variable {ι : Type*}

theorem tropical_sum {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    (∑ i ∈ s, ofReal (f i)) = ofReal (s.sup' hs f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    rw [Finset.sum_insert hi, ih hn, ofReal_add, Finset.sup'_insert hn]

variable [Fintype ι] [Nonempty ι] (w : ι → ι → ℝ) (v : ι → ℝ) {h : ℝ}

def best : ℕ → ι → ℝ
  | 0 => v
  | n+1 => fun i => Finset.univ.sup' univ_nonempty (fun j => w i j + best n j)

def soft (h : ℝ) : ℕ → ι → ℝ
  | 0 => v
  | n+1 => fun i => smoothMax h Finset.univ (fun j => w i j + soft h n j)

def tropicalMatrix : Matrix ι ι MaxPlus := Matrix.of (fun i j => ofReal (w i j))

def positiveMatrix (h : ℝ) : Matrix ι ι ℝ := Matrix.of (fun i j => Real.exp (w i j / h))

section Matrices
variable [DecidableEq ι]

theorem best_power (n : ℕ) :
    (tropicalMatrix w ^ n) *ᵥ (fun j => ofReal (v j)) = fun i => ofReal (best w v n i) := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext i
    simp only [Matrix.mulVec, dotProduct, tropicalMatrix, Matrix.of_apply, ofReal_mul, best]
    exact tropical_sum univ_nonempty _

theorem soft_power (hh : 0 < h) (n : ℕ) :
    (positiveMatrix w h ^ n) *ᵥ (fun j => Real.exp (v j / h)) =
      fun i => Real.exp (soft w v h n i / h) := by
  induction n with
  | zero => simp [soft]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext i
    simp only [Matrix.mulVec, dotProduct, positiveMatrix, Matrix.of_apply, soft, smoothMax,
      mul_div_cancel_left₀ _ hh.ne', add_div, Real.exp_add]
    exact (Real.exp_log (Finset.sum_pos (fun _ _ => by positivity) univ_nonempty)).symm

end Matrices

theorem path_bounds (hh : 0 < h) (n : ℕ) (i : ι) :
    best w v n i ≤ soft w v h n i ∧
    soft w v h n i ≤ best w v n i + n * (h * Real.log (Fintype.card ι)) := by
  induction n generalizing i with
  | zero => simp [best,soft]
  | succ n ih =>
    let f := fun j => w i j + soft w v h n j
    have he := finite_bounds hh univ_nonempty f
    rw [Finset.card_univ] at he
    rw [soft, best]
    refine ⟨le_trans ?_ he.1, le_trans he.2 ?_⟩
    · exact (Finset.sup'_le_iff _ _).mpr fun j hj =>
        Finset.le_sup'_of_le f hj (add_le_add_right (ih j).1 _)
    · rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      apply add_le_add_left
      refine (Finset.sup'_le_iff _ _).mpr (fun j hj => ?_)
      have hle := Finset.le_sup' (fun j => w i j + best w v n j) hj
      unfold f
      exact le_trans (add_le_add_right (ih j).2 _) (by rw [← add_assoc]; exact add_le_add_left hle _)

theorem path_limit (n : ℕ) (i : ι) :
    Tendsto (fun h => soft w v h n i) (𝓝[>] 0) (𝓝 (best w v n i)) := by
  have hc : Continuous (fun h : ℝ => best w v n i + n * (h * Real.log (Fintype.card ι))) := by
    fun_prop
  have hu : Tendsto (fun h => best w v n i + n * (h * Real.log (Fintype.card ι)))
      (𝓝[>] 0) (𝓝 (best w v n i)) := by
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (eventually_mem_nhdsWithin.mono fun _ hh => (path_bounds w v hh n i).1)
    (eventually_mem_nhdsWithin.mono fun _ hh => (path_bounds w v hh n i).2)

end GK.Maslov
