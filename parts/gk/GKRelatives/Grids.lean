import GKRelatives.DeltaIntegral
import GKRelatives.Jackson

/-!
# Discrete time scales, uniform steps and Jackson differences

Every strictly increasing real sequence diverging to +∞ gives a time scale.
All functions on it are relatively continuous. Its Hilger derivative and
integral reduce to explicit difference and weighted summation formulas.

Divergence alone ensures that only finitely many samples can lie below any
given cutoff. This makes the range closed and each sample isolated, even if
the sequence repeats a value. Strict increase is needed for the next index
to give the next time. Across each step the derivative is a secant slope,
and the integral is the width times the value at the left endpoint.

Examples 2.6 and 2.10 of [Dryl2014] give the difference and sum formulas
on the full uniform lattice and on the powers of q starting at one, q > 1.
Here we derive both from a general sequence, adding one interval at a time.
Our uniform grid uses only nonnegative multiples of h. The geometric sum
covers finitely many expanding steps starting at one. The infinite Jackson
series for 0 < q < 1 follows a contracting orbit instead.

## References
[Dryl2014] M. Dryl, A. B. Malinowska and D. F. M. Torres,
"An Inverse Problem of the Calculus of Variations on Arbitrary Time Scales",
International Journal of Difference Equations 9 (2014), 53-66.
-/

noncomputable section
open Filter Set Topology

namespace GK.Hilger
variable {u : ℕ → ℝ} {q h : ℝ}

/-- If the samples tend to positive infinity, every real x has a neighborhood containing no sample value
other than possibly x itself. -/
theorem isolated (hu : Tendsto u atTop atTop) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ Set.range u → y = x := by
  -- Far enough along the sequence, every sample is at least x + 1.
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (eventually_ge_atTop (x+1)))
  -- Only the finite initial segment remains. Remove x from its image to avoid excluding x itself.
  let S := (u '' Set.Iio N) \ {x}
  have hc : IsClosed S := (((Set.finite_Iio N).image u).diff (t := {x})).isClosed
  have hx : x ∈ Sᶜ := fun hx => hx.2 rfl
  -- Stay below x + 1 and outside the closed set of other initial values.
  filter_upwards [gt_mem_nhds (lt_add_one x), hc.isOpen_compl.mem_nhds hx] with y hy hy'
  rintro ⟨n,rfl⟩
  -- A different sample here would have to come from that excluded initial segment.
  by_contra hn
  exact hy' ⟨⟨n,lt_of_not_ge (fun he => (not_le.mpr hy) (hN n he)),rfl⟩, hn⟩

/-- The range of a sequence tending to positive infinity is a time scale, even without monotonicity. -/
def grid (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) : TimeScale where
  carrier := Set.range u
  nonempty := Set.range_nonempty u
  closed := by
    -- At a point outside the range, isolation gives a whole neighborhood missing the range.
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [isolated hu x] with y hy
    exact fun hm => hx (hy hm ▸ hm : x ∈ Set.range u)

variable (hu : Tendsto u atTop atTop) (hs : StrictMono u)
include hu
/-- Every term of a sequence tending to positive infinity belongs to the grid it defines. -/
theorem grid_mem (k : ℕ) : u k ∈ (grid u hu).carrier := ⟨k,rfl⟩

/-- On the range of a sequence tending to positive infinity every function is relatively continuous,
since nearby grid points must coincide with the given point. -/
theorem grid_continuous (f : ℝ → ℝ) : ContinuousOn f (grid u hu).carrier := by
  intro x _
  -- Within the grid the function eventually agrees with the constant value at x.
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (isolated hu x)] with y hy h
  exact congrArg f (h hy).symm

include hs
/-- For a strictly increasing sequence tending to positive infinity, a forward jump advances exactly one
index. -/
theorem grid_sigma (k : ℕ) : sigma (grid u hu) (u k) = u (k+1) := by
  -- Any later value has a larger index and hence is at least the value at the next index.
  refine sigma_eq_of_next _ (grid_mem hu _) (hs (Nat.lt_succ_self k)) ?_
  rintro _ ⟨n,rfl⟩ h
  exact hs.monotone (Nat.succ_le_of_lt (hs.lt_iff_lt.mp h))

/-- On a strictly increasing grid tending to positive infinity, the delta derivative of any function is
the forward increment divided by the step length. -/
theorem grid_delta (f : ℝ → ℝ) (k : ℕ) :
    HasDelta (grid u hu) f ((f (u (k+1)) - f (u k))/(u (k+1) - u k)) (u k) := by
  -- The next sample is strictly larger, so there is a genuine jump.
  have hne : sigma (grid u hu) (u k) ≠ u k := by
    rw [grid_sigma hu hs]
    exact (hs (Nat.lt_succ_self k)).ne'
  -- Every function is continuous on this grid, so the forward quotient applies.
  simpa only [grain, grid_sigma hu hs] using
    scattered_quotient (grid_mem hu k) hne (grid_continuous hu f _ (grid_mem hu k))

/-- For a strictly increasing sequence tending to positive infinity, integrate any function from the
initial point to sample n by summing n left endpoint values weighted by the corresponding step lengths.
-/
theorem grid_integral (f : ℝ → ℝ) (n : ℕ) :
    integral (grid u hu) f (u 0) (u n) =
      ∑ k ∈ Finset.range n, (u (k+1) - u k) * f (u k) := by
  induction n with
  -- The initial interval has length zero and the sum is empty.
  | zero => simp [integral]
  | succ n ih =>
    -- Compute the contribution of the next gap from its actual jump length.
    have he := integral_jump _ (grid_mem hu n) f
    rw [grain, grid_sigma hu hs] at he
    -- Add that gap to the previous interval, just as the finite sum gains its final term.
    rw [← integral_append (grid_continuous hu f) (grid_mem hu 0) (grid_mem hu n)
      (grid_mem hu (n+1)), ih, he, Finset.sum_range_succ]

omit hu hs

/-- A positive step h gives the time scale of nonnegative multiples of h. -/
def uniformGrid (hh : 0 < h) := grid (fun k => h * (k : ℝ))
  (tendsto_natCast_atTop_atTop.const_mul_atTop hh)

/-- At each grid point with positive uniform spacing h, divide any function's forward increment by h. -/
theorem uniform_delta (hh : 0 < h) (f : ℝ → ℝ) (k : ℕ) :
    HasDelta (uniformGrid hh) f ((f (h * ((k+1:ℕ):ℝ)) - f (h * k)) / h) (h*k) := by
  -- Positive scaling preserves the strict order of the natural indices.
  have he : StrictMono (fun k : ℕ => h * (k:ℝ)) :=
    fun _ _ hlt => mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) hh
  -- Apply the general difference formula. Consecutive multiples of h differ by h.
  have hx := grid_delta (tendsto_natCast_atTop_atTop.const_mul_atTop hh) he f k
  simpa [uniformGrid, mul_add] using hx

/-- From zero to n times the positive step h, the integral is h times the sum of the first n samples. -/
theorem uniform_integral (hh : 0 < h) (f : ℝ → ℝ) (n : ℕ) :
    integral (uniformGrid hh) f 0 (h*n) = h * ∑ k ∈ Finset.range n, f (h*k) := by
  -- The step is positive, so the multiples form a strictly increasing sequence.
  have he : StrictMono (fun k : ℕ => h * (k:ℝ)) :=
    fun _ _ hlt => mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) hh
  -- Every interval has width h, which factors out of the sum.
  have hx := grid_integral (tendsto_natCast_atTop_atTop.const_mul_atTop hh) he f n
  simpa [uniformGrid, mul_add, Finset.mul_sum] using hx

/-- For q > 1, the nonnegative integer powers of q give an unbounded grid starting at one. -/
def geometricGrid (hq : 1 < q) := grid (fun k : ℕ => q^k) (tendsto_pow_atTop_atTop_of_one_lt hq)

/-- On the grid of powers of q with q > 1, every function has Jackson difference as its delta derivative.
-/
theorem geometric_delta (hq : 1 < q) (f : ℝ → ℝ) (k : ℕ) :
    HasDelta (geometricGrid hq) f (Jackson.D q f (q^k)) (q^k) := by
  -- Powers increase strictly, and multiplying by q gives the next point in the difference formula.
  have he : StrictMono (fun k : ℕ => q^k) := fun _ _ hlt => pow_lt_pow_right₀ hq hlt
  simpa only [geometricGrid, Jackson.D, pow_succ'] using
    grid_delta (tendsto_pow_atTop_atTop_of_one_lt hq) he f k

/-- For q > 1 the integral from one to q^n weights each of the first n values by the corresponding sample
point times (q - 1). -/
theorem geometric_integral (hq : 1 < q) (f : ℝ → ℝ) (n : ℕ) :
    integral (geometricGrid hq) f 1 (q^n) = (q-1) * ∑ k ∈ Finset.range n, q^k*f (q^k) := by
  -- Apply the general sum formula to the strictly increasing powers of q.
  have he : StrictMono (fun k : ℕ => q^k) := fun _ _ hlt => pow_lt_pow_right₀ hq hlt
  have hx := grid_integral (tendsto_pow_atTop_atTop_of_one_lt hq) he f n
  -- Start at one and write the next power as q times the current one.
  simp only [pow_zero, pow_succ'] at hx
  -- The difference of the two powers is the current power times (q - 1).
  rw [geometricGrid, hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end GK.Hilger
