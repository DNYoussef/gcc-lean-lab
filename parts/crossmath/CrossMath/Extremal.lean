import CrossMath.Weights

/-!
# Equality and extremals in the coefficient-flow argument

Sharpness at a single coefficient forces equality in the Milin inequality
and vanishing of each positive-weight square. These results apply to any
order with a verified table. The Koebe dynamics exist at every order.

Sharpness at coefficient number n plus one leaves no room for a deficit in the exponential
bound. The flow functional therefore starts and ends at zero. Monotonicity keeps it there, and
`Flow.square_zero` isolates each square with a strictly positive weight at positive time.

Compare [DeBranges1985], pp. 138 and 147-148, and [Rosenthal1989], Lemma 5-7 and Section 6.
Their analytic setting allows a classification of extremal maps. Here `Weights.Table.extremal`
assumes the dynamics, the exponential recurrence, a table and a coefficient of sharp norm n+1.
It gives component identities at positive times. The tables cover orders through ten. The example
`koebeDynamics` needs no table.

References
[DeBranges1985] L. de Branges, A proof of the Bieberbach conjecture, Acta Mathematica 154, 1985,
doi:10.1007/BF02392821.
[Rosenthal1989] J. S. Rosenthal, The Bieberbach Conjecture, minor thesis, January, 1989.
-/
noncomputable section
namespace CrossMath.Bieberbach
open Filter Topology Finset
variable {n : ℕ}

/-- Bound one convolution coefficient in norm by the total squared norm of its input segment. -/
theorem coeff_le_mass (β : ℕ → ℂ) (n : ℕ) : ‖coeff β n‖ ≤ mass β n := by
  -- Both inputs to the convolution are the same sequence, so the two mass factors agree.
  have c : ‖coeff β n‖^2 ≤ mass β n * mass β n := by
    simpa only [coeff, mass, Nat.add_sub_cancel] using convolution_bound β β (n+1)
  have hp : 0 ≤ mass β n := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- For the initial flow data, the exponential recurrence and coefficient norm n+1 force
the initial Milin sum to vanish. -/
theorem Flow.equality_milin (F : Flow n) {β : ℕ → ℂ}
    (hr : ExpRec (fun i => F.γ i 0) β) (eq : ‖coeff β n‖ = (n:ℝ)+1) :
    milin (fun i => F.γ i 0) n = 0 := by
  refine le_antisymm F.milin_nonpos ?_
  -- Compare the sharp value to the full chain ending at the exponential bound.
  have h := (coeff_le_mass β n).trans (lebedev_milin hr n)
  rw [eq] at h
  have hp : 0 < (n:ℝ)+1 := by positivity
  -- The positive leading factor cancels. An exponential at least one has nonnegative exponent.
  have ht := (le_mul_iff_one_le_right hp).mp h
  simpa only [zero_mul] using (le_div_iff₀ hp).mp (Real.one_le_exp_iff.mp ht)

/-- A monotone functional starting at zero and tending to zero vanishes on the nonnegative ray. -/
theorem Flow.flat (F : Flow n) (he : milin (fun i => F.γ i 0) n = 0)
    {t : ℝ} (ht : 0 ≤ t) : functional F.γ F.τ n t = 0 := by
  -- At zero the initial weights give precisely the assumed Milin sum.
  have hz : functional F.γ F.τ n 0 = 0 := by
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro i hi
    rw [F.initial i (mem_range.mp hi), mul_comm]
  apply le_antisymm
  -- The limiting value bounds every earlier value from above.
  · apply ge_of_tendsto F.limit
    filter_upwards [eventually_ge_atTop t] with u hu
    exact F.monotone ht (ht.trans hu) hu
  · exact hz ▸ F.monotone (Set.left_mem_Ici) ht ht

/-- At positive time an active square of positive weight must vanish along a flat flow. -/
theorem Flow.square_zero (F : Flow n) (he : milin (fun i => F.γ i 0) n = 0)
    {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < n) (hq : 0 < F.q i t) :
    F.u (i+1) t = - F.u i t := by
  have hd := F.sum_of_squares ht.le
  -- Positive time gives a neighborhood on which the functional is constant.
  have e : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t] functional F.γ F.τ n := by
    filter_upwards [le_mem_nhds ht] with x hx
    exact (F.flat he hx).symm
  have hs := (hd.congr_of_eventuallyEq e).unique (hasDerivAt_const _ _)
  -- Its derivative is zero, so each nonnegative summand vanishes individually.
  have heq := (sum_eq_zero_iff_of_nonneg (s := range n)
    (f := fun j => ‖F.u (j+1) t + F.u j t‖^2 * F.q j t)
    (fun j hj => mul_nonneg (sq_nonneg _) (F.nonneg _ (mem_range.mp hj) t ht.le))).mp hs i
      (mem_range.mpr hi)
  -- The selected weight cannot account for the zero product.
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_right hq.ne')))

/-- A sharp coefficient forces alternating adjacent states, stationary log coefficients and the
prescribed moduli at each active index and positive time. -/
theorem Weights.Table.extremal (W : Weights.Table n) (D : Dynamics n)
    {β : ℕ → ℂ} (hr : ExpRec (fun i => D.γ i 0) β) (eq : ‖coeff β n‖ = (n:ℝ)+1)
    {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < n) :
    D.u (i+1) t = -D.u i t ∧ HasDerivAt (D.γ (i+1)) 0 t ∧
      ((i:ℝ)+1) * ‖D.γ (i+1) t‖ = 1 := by
  -- Construct the flow from the table to obtain strict positivity at every active index.
  let F := W.flow D
  have he := F.equality_milin hr eq
  have hu (j : ℕ) (hj : j < n) : D.u (j+1) t = -D.u j t :=
    F.square_zero he ht hj (W.positive hj ht)
  -- Negating the preceding state preserves its norm, starting at one half.
  have hm (j : ℕ) (hj : j ≤ n) : ‖D.u j t‖ = 1/2 := by
    induction j with
    | zero => exact D.u0 t ht.le
    | succ j ih => rw [hu j hj, norm_neg, ih (by omega)]
  refine ⟨hu i hi, ?_, ?_⟩
  -- The drive equation contains the sum of two opposite states.
  · simpa only [hu i hi, neg_add_cancel, mul_zero] using D.drive i hi t ht.le
  -- Their difference has norm one. The phase factor leaves this norm unchanged.
  · have h := congrArg norm (D.split i hi t ht.le)
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ i+1),
      norm_mul, D.phase_unit i hi t ht.le, one_mul, hu i hi,
      show -D.u i t - D.u i t = -(2*D.u i t) by ring, norm_neg, norm_mul, hm i hi.le] at h
    norm_num at h
    exact h

/-- Alternating half-units give an extremal solution at every order. -/
def koebeDynamics (n : ℕ) : Dynamics n where
  γ i _ := koebeLog i
  u i _ := (-1:ℂ)^i / 2
  phase i _ := (-1:ℂ)^(i+1)
  u0 _ _ := by norm_num
  phase_unit i _ _ _ := by simp [norm_pow]
  split i _ _ _ := by
    rw [Complex.real_smul, koebeLog, ← Nat.cast_succ, Complex.ofReal_natCast,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]
    -- Squaring any alternating sign gives one, which cancels the two sign factors.
    have hs : ((-1:ℂ)^i)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pow_succ]
    linear_combination -hs
  drive i _ t _ := by
    -- The driving sum vanishes and the logarithmic coefficients are constant.
    rw [pow_succ, show (-1:ℂ)^i * -1 / 2 + (-1:ℂ)^i/2 = 0 by ring, mul_zero]
    exact hasDerivAt_const t _
  bounded i _ := ⟨‖koebeLog (i+1)‖, fun _ _ => le_rfl⟩

/-- The unit sequence attains the bound. For checked orders the table argument also gives
vanishing derivatives at positive times. -/
theorem checked_sharp (hn : n ≤ 10) :
    ‖coeff (fun _ => 1) n‖ = (n:ℝ)+1 ∧
    ∀ t : ℝ, 0 < t → ∀ i < n, HasDerivAt ((koebeDynamics n).γ (i+1)) 0 t := by
  refine ⟨koebe_sharp n, fun _ ht _ hi => ?_⟩
  -- Use the derivative part of the general equality result with the checked table.
  exact ((Weights.checked hn).extremal (koebeDynamics n) koebe_rec (koebe_sharp n) ht hi).2.1

end CrossMath.Bieberbach
