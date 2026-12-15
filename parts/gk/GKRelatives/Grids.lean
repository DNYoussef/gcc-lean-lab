import GKRelatives.DeltaIntegral
import GKRelatives.Jackson

/-!
# Discrete time scales, uniform steps and Jackson differences

Every strictly increasing real sequence diverging to +∞ gives a time scale.
All functions on it are relatively continuous. Its Hilger derivative and
integral reduce to explicit difference and weighted summation formulas.
-/

noncomputable section
open Filter Set Topology

namespace GK.Hilger
variable {u : ℕ → ℝ} {q h : ℝ}

theorem isolated (hu : Tendsto u atTop atTop) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ Set.range u → y = x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (eventually_ge_atTop (x+1)))
  let S := (u '' Set.Iio N) \ {x}
  have hc : IsClosed S := (((Set.finite_Iio N).image u).diff (t := {x})).isClosed
  have hx : x ∈ Sᶜ := fun hx => hx.2 rfl
  filter_upwards [gt_mem_nhds (lt_add_one x), hc.isOpen_compl.mem_nhds hx] with y hy hy'
  rintro ⟨n,rfl⟩
  by_contra hn
  exact hy' ⟨⟨n,lt_of_not_ge (fun he => (not_le.mpr hy) (hN n he)),rfl⟩, hn⟩

def grid (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) : TimeScale where
  carrier := Set.range u
  nonempty := Set.range_nonempty u
  closed := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [isolated hu x] with y hy
    exact fun hm => hx (hy hm ▸ hm : x ∈ Set.range u)

variable (hu : Tendsto u atTop atTop) (hs : StrictMono u)
include hu
theorem grid_mem (k : ℕ) : u k ∈ (grid u hu).carrier := ⟨k,rfl⟩

theorem grid_continuous (f : ℝ → ℝ) : ContinuousOn f (grid u hu).carrier := by
  intro x _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (isolated hu x)] with y hy h
  exact congrArg f (h hy).symm

include hs
theorem grid_sigma (k : ℕ) : sigma (grid u hu) (u k) = u (k+1) := by
  refine sigma_eq_of_next _ (grid_mem hu _) (hs (Nat.lt_succ_self k)) ?_
  rintro _ ⟨n,rfl⟩ h
  exact hs.monotone (Nat.succ_le_of_lt (hs.lt_iff_lt.mp h))

theorem grid_delta (f : ℝ → ℝ) (k : ℕ) :
    HasDelta (grid u hu) f ((f (u (k+1)) - f (u k))/(u (k+1) - u k)) (u k) := by
  have hne : sigma (grid u hu) (u k) ≠ u k := by
    rw [grid_sigma hu hs]
    exact (hs (Nat.lt_succ_self k)).ne'
  simpa only [grain, grid_sigma hu hs] using
    scattered_quotient (grid_mem hu k) hne (grid_continuous hu f _ (grid_mem hu k))

theorem grid_integral (f : ℝ → ℝ) (n : ℕ) :
    integral (grid u hu) f (u 0) (u n) =
      ∑ k ∈ Finset.range n, (u (k+1) - u k) * f (u k) := by
  induction n with
  | zero => simp [integral]
  | succ n ih =>
    have he := integral_jump _ (grid_mem hu n) f
    rw [grain, grid_sigma hu hs] at he
    rw [← integral_append (grid_continuous hu f) (grid_mem hu 0) (grid_mem hu n)
      (grid_mem hu (n+1)), ih, he, Finset.sum_range_succ]

omit hu hs

def uniformGrid (hh : 0 < h) := grid (fun k => h * (k : ℝ))
  (tendsto_natCast_atTop_atTop.const_mul_atTop hh)

theorem uniform_delta (hh : 0 < h) (f : ℝ → ℝ) (k : ℕ) :
    HasDelta (uniformGrid hh) f ((f (h * ((k+1:ℕ):ℝ)) - f (h * k)) / h) (h*k) := by
  have he : StrictMono (fun k : ℕ => h * (k:ℝ)) :=
    fun _ _ hlt => mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) hh
  have hx := grid_delta (tendsto_natCast_atTop_atTop.const_mul_atTop hh) he f k
  simpa [uniformGrid, mul_add] using hx

theorem uniform_integral (hh : 0 < h) (f : ℝ → ℝ) (n : ℕ) :
    integral (uniformGrid hh) f 0 (h*n) = h * ∑ k ∈ Finset.range n, f (h*k) := by
  have he : StrictMono (fun k : ℕ => h * (k:ℝ)) :=
    fun _ _ hlt => mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) hh
  have hx := grid_integral (tendsto_natCast_atTop_atTop.const_mul_atTop hh) he f n
  simpa [uniformGrid, mul_add, Finset.mul_sum] using hx

def geometricGrid (hq : 1 < q) := grid (fun k : ℕ => q^k) (tendsto_pow_atTop_atTop_of_one_lt hq)

theorem geometric_delta (hq : 1 < q) (f : ℝ → ℝ) (k : ℕ) :
    HasDelta (geometricGrid hq) f (Jackson.D q f (q^k)) (q^k) := by
  have he : StrictMono (fun k : ℕ => q^k) := fun _ _ hlt => pow_lt_pow_right₀ hq hlt
  simpa only [geometricGrid, Jackson.D, pow_succ'] using
    grid_delta (tendsto_pow_atTop_atTop_of_one_lt hq) he f k

theorem geometric_integral (hq : 1 < q) (f : ℝ → ℝ) (n : ℕ) :
    integral (geometricGrid hq) f 1 (q^n) = (q-1) * ∑ k ∈ Finset.range n, q^k*f (q^k) := by
  have he : StrictMono (fun k : ℕ => q^k) := fun _ _ hlt => pow_lt_pow_right₀ hq hlt
  have hx := grid_integral (tendsto_pow_atTop_atTop_of_one_lt hq) he f n
  simp only [pow_zero, pow_succ'] at hx
  rw [geometricGrid, hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end GK.Hilger
