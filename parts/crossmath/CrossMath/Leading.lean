import CrossMath.Response

/-!
# What survives the max-plus limit

After removing the leading exponent, the surviving coefficients add.
The same limit controls the elasticity and the first error term in
Maslov addition, even when there are ties for the largest exponent.

Keep every index that attains the largest power. For `intercept` their positive coefficients add
before taking the logarithm. This is the diagonal case of [WeisKnauf2012]. In the
5 September 2012 preprint see the definition of free energy on p. 14 and Lemma 9,
equations (20)-(22), on p. 15. Use diagonal matrices for the offsets and powers.
The maximal spectral projection selects exactly those indices.

With zero offsets each surviving term contributes one. Thus `maslov_ties` recovers the logarithm
of the number of maximizers by scaling the error from the positive side. In the shell example
from [ConwaySloane1997], p. 2374, only the quadratic term survives.

References
[WeisKnauf2012] S. Weis and A. Knauf, Entropy Distance: New Quantum Phenomena, Journal of
Mathematical Physics 53, 102206, 2012, doi:10.1063/1.4757652.
[ConwaySloane1997] J. H. Conway and N. J. A. Sloane, Low-dimensional lattices. VII. Coordination
sequences, Proc. R. Soc. Lond. A 453, 1997, doi:10.1098/rspa.1997.0126.
-/
noncomputable section
namespace CrossMath.Leading
open Response Dominance Filter Topology Finset Real
variable {ι : Type*} {s : Finset ι} (c p : ι → ℝ)

/-- Indices attaining the largest power on the chosen nonempty support. -/
def leaders (hs : s.Nonempty) (p : ι → ℝ) := s.filter fun i => p i = s.sup' hs p

/-- A finite nonempty support always has at least one maximizing index. -/
theorem nonempty (hs : s.Nonempty) : (leaders hs p).Nonempty := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' hs p
  exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩

/-- Add the coefficients of all maximal powers, allowing different offsets at a tie. -/
def coeff (hs : s.Nonempty) (c p : ι → ℝ) := ∑ i ∈ leaders hs p, exp (c i)

/-- At least one strictly positive contribution remains after selecting maximal powers. -/
theorem coeff_pos (hs : s.Nonempty) : 0 < coeff hs c p :=
  sum_pos (fun _ _ => exp_pos _) (nonempty p hs)

/-- After factoring out the fastest exponential, only terms at maximal power contribute to the
limit, even with signed multipliers. -/
theorem reduce (hs : s.Nonempty) (v : ι → ℝ) :
    Tendsto (fun t : ℝ => (∑ i ∈ s, w c p t i * v i) / exp (s.sup' hs p * t)) atTop
      (𝓝 (∑ i ∈ leaders hs p, exp (c i) * v i)) := by
  -- Rewrite the filtered answer as a sum over the original support with zero on omitted
  -- indices.
  rw [leaders, sum_filter]
  simp only [sum_div]
  apply tendsto_finset_sum
  intro i hi
  -- At a maximizing index the common exponential cancels exactly.
  by_cases he : p i = s.sup' hs p
  · simp only [if_pos he, w, he, exp_add]
    refine (tendsto_const_nhds (x := exp (c i) * v i) (f := atTop)).congr fun t => ?_
    field_simp <;> ring
  · rw [if_neg he]
    -- Every other power has strictly negative difference from the maximum.
    have hn := sub_neg.mpr (lt_of_le_of_ne (le_sup' p hi) he)
    have ht := (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop_of_neg hn
    -- The resulting exponential tends to zero even with a fixed signed multiplier.
    have h := ((Real.tendsto_exp_atBot.comp ht).const_mul (exp (c i))).mul_const (v i)
    rw [mul_zero, zero_mul] at h
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, id_eq, sub_mul, exp_sub, w, exp_add]
    ring

/-- Dividing the total by its leading exponential leaves the combined leading coefficient. -/
theorem normalized (hs : s.Nonempty) :
    Tendsto (fun t : ℝ => total s c p t / exp (s.sup' hs p * t)) atTop
      (𝓝 (coeff hs c p)) := by
  -- Unit multipliers recover the total.
  simpa only [mul_one] using reduce c p hs (fun _ => 1)

/-- Subtracting the maximal linear growth from the log total leaves the log leading coefficient
in the limit. -/
theorem intercept (hs : s.Nonempty) :
    Tendsto (fun t => log (total s c p t) - s.sup' hs p * t) atTop
      (𝓝 (log (coeff hs c p))) := by
  -- The limiting coefficient is positive, so the real logarithm is continuous there.
  refine ((normalized c p hs).log (coeff_pos c p hs).ne').congr fun t => ?_
  rw [log_div (total_pos c p hs t).ne' (exp_pos _).ne',log_exp]

/-- The slope tends to the maximal power even when several terms reach it. -/
theorem exponent_limit (hs : s.Nonempty) :
    Tendsto (slope s c p) atTop (𝓝 (s.sup' hs p)) := by
  -- Normalize both moments by the same leading exponential before taking their ratio.
  have h := (reduce c p hs p).div (normalized c p hs) (coeff_pos c p hs).ne'
  -- All surviving exponents agree. Factor that single value out of the weighted sum.
  have h1 : (∑ i ∈ leaders hs p, exp (c i) * p i) = coeff hs c p * s.sup' hs p := by
    rw [coeff, sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [h1, mul_div_cancel_left₀ _ (coeff_pos c p hs).ne'] at h
  refine h.congr fun t => ?_
  rw [Pi.div_apply, div_div_div_cancel_right₀ (exp_pos _).ne']
  rfl

/-- The scaled error is exactly the logarithm of the tie multiplicity in the limit. -/
theorem maslov_ties (hs : s.Nonempty) :
    Tendsto (fun h => (Maslov.finiteSoft s p h - s.sup' hs p)/h) (𝓝[>] (0:ℝ))
      (𝓝 (log (leaders hs p).card)) := by
  -- With zero offsets the leading coefficient is a count.
  have e : coeff hs (fun _ => 0) p = (leaders hs p).card := by simp [coeff]
  -- Inverting a positive temperature that tends to zero gives a parameter tending to infinity.
  have h := (intercept (fun _ => 0) p hs).comp tendsto_inv_nhdsGT_zero
  rw [e] at h
  refine h.congr' ?_
  -- Work only where the temperature is positive, so cancellation is valid.
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : 0 < h := hh
  simp only [Function.comp_apply, total, w, zero_add, Maslov.finiteSoft,
    ← div_eq_mul_inv, sub_div, mul_div_cancel_left₀ _ hn.ne']

/-- Subtract twice the log radius from the log shell count. The difference varies with
the radius and tends to the logarithm of ten as the integer radius tends to infinity. -/
theorem shell_leading_coefficient :
    Tendsto (fun n : ℕ => log (Frequency.count n) - 2*log n) atTop (𝓝 (log 10)) := by
  -- Among the two shell powers, the quadratic one is largest.
  have hmax : Finset.univ.sup' Finset.univ_nonempty powers = 2 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro b _
      cases b <;> norm_num [powers]
    · exact Finset.le_sup' powers (mem_univ true)
  -- There is one maximizing Boolean label.
  have hl : leaders univ_nonempty powers = {true} := by
    ext b
    cases b <;> norm_num [leaders, hmax, powers]
  -- Compose the logarithmic intercept limit with the log of the integer radius.
  have h := (intercept offsets powers univ_nonempty).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [coeff, hl, sum_singleton, show offsets true = log 10 from rfl,
    exp_log (by norm_num : (0:ℝ)<10)] at h
  refine h.congr' ?_
  -- Discard radius zero before using the shell count formula.
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, hmax]
  rw [Frequency.count, ← Frequency.shell_lattice hn]
  have he := congrArg Subtype.val (congrFun shell_as_mixture ⟨n,hp⟩)
  rw [show total univ offsets powers (log n) = (Frequency.shell n).val from he.symm]

end CrossMath.Leading
