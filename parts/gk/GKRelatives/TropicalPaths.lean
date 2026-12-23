import GKRelatives.Maslov
import Mathlib.Data.Matrix.Mul

/-!
# From weighted path sums to max-plus matrix powers

Take a positive temperature h for the comparison below.
For a finite nonempty state space with finite edge scores, a length-n dynamic
program in log-sum-exp coordinates is an ordinary positive matrix power.
Replacing log-sum-exp by max gives a max-plus matrix power. After n moves, the
smoothed score lies between the optimum and that value plus n times the temperature times log(state count).

Think of w i j as the score for moving from i to j and v j as the
reward for stopping at j. States may repeat. Equation (2.1) of
[Merlet2013] gives the optimal walk interpretation of max-plus powers
with specified endpoints. Here the final vector carries the terminal
reward. The identities below follow the recursion directly, taking
one matrix row at a time, without constructing a set of walks.

For h positive, the error estimate uses the finite log-sum-exp inequality
of [Blanchard2019] in the temperature-scaled form proved in `finite_bounds`.
All next states share the same bound on the old error. Taking the maximum
preserves that bound. Smoothing increases the error allowance by at
most h times the logarithm of the number of states. The limit keeps the number of steps fixed.

## References
[Merlet2013] G. Merlet, T. Nowak and S. Sergeev, "Weak CSR expansions
and transience bounds in max-plus algebra", 2013, arXiv:1310.2475.
[Blanchard2019] P. Blanchard, D. J. Higham and N. J. Higham, "Accurate
Computation of the Log-Sum-Exp and Softmax Functions", 2019, arXiv:1909.03469.
-/

noncomputable section
open Filter Topology Finset
open scoped Matrix
namespace GK.Maslov

variable {ι : Type*}

/-- A nonempty finite sum of embedded scores represents their maximum. Nonemptiness rules out minus
infinity. -/
theorem tropical_sum {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    (∑ i ∈ s, ofReal (f i)) = ofReal (s.sup' hs f) := by
  classical
  -- Remove one index. The empty starting case contradicts nonemptiness.
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    -- A singleton has its own score. Otherwise the previous maximum exists.
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    -- Adding the removed score takes the larger of that score and the previous maximum.
    rw [Finset.sum_insert hi, ih hn, ofReal_add, Finset.sup'_insert hn]

variable [Fintype ι] [Nonempty ι] (w : ι → ι → ℝ) (v : ι → ℝ) {h : ℝ}

/-- With zero moves take the terminal reward. Otherwise maximize the first edge score plus the best
score for the remaining moves. -/
def best : ℕ → ι → ℝ
  | 0 => v
  | n+1 => fun i => Finset.univ.sup' univ_nonempty (fun j => w i j + best n j)

/-- Replace the maximum by the log-sum-exp formula. Lean defines this for all h. We use h positive for
the smooth maximum interpretation and error bounds. -/
def soft (h : ℝ) : ℕ → ι → ℝ
  | 0 => v
  | n+1 => fun i => smoothMax h Finset.univ (fun j => w i j + soft h n j)

/-- Embed each edge score so a row product combines alternatives by maximum. -/
def tropicalMatrix : Matrix ι ι MaxPlus := Matrix.of (fun i j => ofReal (w i j))

/-- Exponentiate each scaled score to obtain an ordinary positive weight. -/
def positiveMatrix (h : ℝ) : Matrix ι ι ℝ := Matrix.of (fun i j => Real.exp (w i j / h))

section Matrices
variable [DecidableEq ι]

/-- On a finite nonempty state space with decidable equality, applying the nth max-plus power to the
terminal scores gives the embedded optimum for n moves. -/
theorem best_power (n : ℕ) :
    (tropicalMatrix w ^ n) *ᵥ (fun j => ofReal (v j)) = fun i => ofReal (best w v n i) := by
  -- The zeroth power leaves the terminal vector unchanged.
  induction n with
  | zero => simp [best]
  | succ n ih =>
    -- Split off the leftmost matrix so that the induction hypothesis evaluates the tail.
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext i
    -- Multiplication adds the edge score. The row sum then takes the maximum over successors.
    simp only [Matrix.mulVec, dotProduct, tropicalMatrix, Matrix.of_apply, ofReal_mul, best]
    exact tropical_sum univ_nonempty _

/-- For h positive on a finite nonempty state space with decidable equality, apply the nth ordinary
matrix power to the terminal weights. The output at i is `exp(soft w v h n i / h)`. -/
theorem soft_power (hh : 0 < h) (n : ℕ) :
    (positiveMatrix w h ^ n) *ᵥ (fun j => Real.exp (v j / h)) =
      fun i => Real.exp (soft w v h n i / h) := by
  -- At zero moves the identity matrix returns the terminal weights.
  induction n with
  | zero => simp [soft]
  | succ n ih =>
    -- Compute the remaining n moves first, then take the row for the initial state.
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext i
    -- Each edge weight times the continuation weight is the exponential of their combined score
    -- divided by h.
    simp only [Matrix.mulVec, dotProduct, positiveMatrix, Matrix.of_apply, soft, smoothMax,
      mul_div_cancel_left₀ _ hh.ne', add_div, Real.exp_add]
    -- The row sum contains a positive term and all terms are positive, so exp cancels log.
    exact (Real.exp_log (Finset.sum_pos (fun _ _ => by positivity) univ_nonempty)).symm

end Matrices

/-- For h positive on a finite nonempty state space, the smoothed score lies between the optimum and
that optimum plus n times h times the logarithm of the number of states. -/
theorem path_bounds (hh : 0 < h) (n : ℕ) (i : ι) :
    best w v n i ≤ soft w v h n i ∧
    soft w v h n i ≤ best w v n i + n * (h * Real.log (Fintype.card ι)) := by
  -- Prove the bound for every starting state together, since the next state may be any of them.
  induction n generalizing i with
  | zero => simp [best,soft]
  | succ n ih =>
    -- Apply the one-step estimate to edge scores plus the already smoothed continuation values.
    let f := fun j => w i j + soft w v h n j
    have he := finite_bounds hh univ_nonempty f
    rw [Finset.card_univ] at he
    rw [soft, best]
    refine ⟨le_trans ?_ he.1, le_trans he.2 ?_⟩
    -- For the lower bound each best continuation is bounded by its smoothed counterpart.
    · exact (Finset.sup'_le_iff _ _).mpr fun j hj =>
        Finset.le_sup'_of_le f hj (add_le_add_right (ih j).1 _)
    -- Separate the last smoothing cost. Each candidate is at most the new optimum plus the old
    -- allowance.
    · rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      apply add_le_add_left
      refine (Finset.sup'_le_iff _ _).mpr (fun j hj => ?_)
      have hle := Finset.le_sup' (fun j => w i j + best w v n j) hj
      unfold f
      exact le_trans (add_le_add_right (ih j).2 _) (by rw [← add_assoc]; exact add_le_add_left hle _)

/-- For a fixed horizon and initial state in a finite nonempty space, the smoothed score converges to
the optimum as h tends to zero from above. -/
theorem path_limit (n : ℕ) (i : ι) :
    Tendsto (fun h => soft w v h n i) (𝓝[>] 0) (𝓝 (best w v n i)) := by
  -- At fixed n the upper bound is continuous in h and equals the optimum at zero.
  have hc : Continuous (fun h : ℝ => best w v n i + n * (h * Real.log (Fintype.card ι))) := by
    fun_prop
  have hu : Tendsto (fun h => best w v n i + n * (h * Real.log (Fintype.card ι)))
      (𝓝[>] 0) (𝓝 (best w v n i)) := by
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  -- Squeeze between that upper bound and the constant optimum on the positive side.
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (eventually_mem_nhdsWithin.mono fun _ hh => (path_bounds w v hh n i).1)
    (eventually_mem_nhdsWithin.mono fun _ hh => (path_bounds w v hh n i).2)

end GK.Maslov
