import GrossmanKatz.Geometric
import GrossmanKatz.Scales
import GrossmanKatz.Averages
import Synergetics.Consequences
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Units, geometric means, and the limits of a change of coordinates

The Synergetics reference tetrahedron has raw squared edge 2. Its actual
Lebesgue measure supplies a GK scale, including the signed extension needed
by GK.Scale. Only nonnegative values occur as geometric volumes.
-/
noncomputable section
namespace CrossMath.Units
open GK Synergetics MeasureTheory Real Filter Topology

def units (u : ℝ) (hu : 0 < u) : GK.Scale ℝ where
  toFun x := x / u
  invFun x := x * u
  left_inv x := div_mul_cancel₀ x hu.ne'
  right_inv x := mul_div_cancel_right₀ x hu.ne'

def tetra : GK.Scale ℝ := units _ unit_measure_pos

theorem tetra_value (a b c d : Point) :
    tetra (volume.real (hull a b c d)) = tv a b c d :=
  (tv_eq_volume_ratio a b c d).symm

theorem unit_add (u : ℝ) (hu : 0 < u) (x y : ℝ) :
    GK.add (units u hu) x y = x + y := by
  change (x*u + y*u)/u = x+y
  rw [← add_mul, mul_div_cancel_right₀ _ hu.ne']

/-- Ordinary numerical multiplication needs one factor of the unit. -/
theorem unit_mul (u : ℝ) (hu : 0 < u) (x y : ℝ) :
    GK.mul (units u hu) x y = x*y*u := by
  change (x*u * (y*u))/u = x*y*u
  field_simp <;> ring

theorem ratio_fixed {x y u : ℝ} (hu : 0 < u) :
    units u hu x / units u hu y = x/y := by
  change (x/u)/(y/u) = x/y
  rw [div_div_div_cancel_right₀ hu.ne']

/-- The full ordered-field change of representation specialized to a tetrahedron. -/
theorem change_to_exp (a b c d : Point) :
    ((GK.Number.change tetra geometric ⟨tv a b c d⟩).val).val =
      exp (volume.real (hull a b c d)) := by
  rw [← tetra_value, GK.Number.change_val]
  simp [GK.convert]

/-- A genuine dissection becomes a product identity under geometric addition. -/
theorem product_of_dissection {ι : Type*} [Fintype ι] {K : Set Point} {f : ι → Set Point}
    (D : Synergetics.Dissection K f) (hc : ∀ i, IsCompact (f i))
    (hv : ∀ i, Convex ℝ (f i)) :
    (geometric (relativeVolume K)).val = ∏ i, (geometric (relativeVolume (f i))).val := by
  rw [dissection_sum D hc hv]
  simp only [geometric_apply, Real.exp_sum]

theorem encoded_fcc {a b c d : Synergetics.Lattice.Site}
    (ha : Synergetics.Lattice.fcc a) (hb : Synergetics.Lattice.fcc b)
    (hc : Synergetics.Lattice.fcc c) (hd : Synergetics.Lattice.fcc d) :
    ∃ n : ℕ, (geometric (tetra (volume.real (hull (Synergetics.Lattice.embed a)
      (Synergetics.Lattice.embed b) (Synergetics.Lattice.embed c)
      (Synergetics.Lattice.embed d))))).val = (exp 1)^n := by
  obtain ⟨n, hn⟩ := Synergetics.Lattice.fcc_whole ha hb hc hd
  refine ⟨n, ?_⟩
  rw [tetra_value, hn, geometric_apply, ← Real.exp_nat_mul, mul_one]

/-- The generator convention of the supplied calculus maps a linear law to an exponential. -/
theorem exponential_growth (r b t : ℝ) :
    (uniform classical geometric r b t).val = exp (r*t+b) ∧
    HasD classical geometric (uniform classical geometric r b) (geometric r) t :=
  ⟨geometric_uniform _ _ _, uniform_hasD _ _ _ _ _⟩

/-- A ratio midpoint. Unlike an integral over an interval of zero length,
this finite equal-weight mean is defined also when x = y. -/
def midpoint (x y : Pos) : Pos :=
  GK.Means.mean geometric Finset.univ (fun b : Bool => if b then x else y)

theorem midpoint_value (x y : Pos) :
    (midpoint x y).val = √(x.val*y.val) := by
  rw [midpoint, GK.Means.mean_geometric_eq_prod]
  simp [Fintype.prod_bool, Real.sqrt_eq_rpow, one_div]

theorem midpoint_scaled (r x y : Pos) :
    (midpoint (GK.add geometric r x) (GK.add geometric r y)).val =
      r.val * (midpoint x y).val := by
  rw [midpoint_value, midpoint_value, geo_add, geo_add,
    show r.val * x.val * (r.val * y.val) = r.val^2 * (x.val*y.val) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq r.property.le]

theorem midpoint_iff (x y m : Pos) :
    midpoint x y = m ↔ m.val / x.val = y.val / m.val := by
  rw [Subtype.ext_iff, midpoint_value, div_eq_div_iff x.property.ne' m.property.ne',
      mul_comm y.val, ← sq, Real.sqrt_eq_iff_eq_sq (mul_pos x.property y.property).le
        m.property.le, eq_comm]

/-- Positive solution of the extreme-and-mean ratio condition. -/
theorem golden_characterization (x : Pos) :
    midpoint ⟨1, one_pos⟩ ⟨x.val + 1, add_pos x.property one_pos⟩ = x ↔ x.val = goldenRatio := by
  rw [midpoint_iff, div_eq_div_iff one_ne_zero x.property.ne']
  simp only [mul_one, ← sq]
  constructor
  · intro h
    have hn : 0 < x.val + goldenRatio - 1 := by linarith [x.property, one_lt_gold]
    apply sub_eq_zero.mp
    apply mul_eq_zero.mp (show (x.val - goldenRatio) * (x.val + goldenRatio - 1) = 0 by
      nlinarith [gold_sq]) |>.resolve_right hn.ne'
  · intro h
    rw [h, gold_sq]

/-- Fuller's S3 in the edge-2 convention, distinct from raw lattice coordinates. -/
def S3 : ℝ := 3 * √2 / 4

theorem S3_conversion :
    S3 * (2*√2 / 3) = 1 ∧ S3 * (√2)^3 = 3 ∧ S3^2 = 9/8 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold S3
  constructor
  · nlinarith
  constructor
  · rw [pow_succ, hs]
    nlinarith
  · nlinarith

theorem S3_midpoint :
    (midpoint ⟨1, one_pos⟩ ⟨9/8, by norm_num⟩).val = S3 := by
  rw [midpoint_value, one_mul]
  change √(9 / 8) = S3
  rw [← S3_conversion.2.2, Real.sqrt_sq]
  unfold S3
  positivity

/-- Conjugating the *whole problem* preserves the failure of a finite limit. -/
theorem no_limit_transport {A B : Type*} (α : Scale A) (β : Scale B)
    (f : ℝ → ℝ) (a : ℝ) :
    (¬ ∃ d, TendsTo α β (transport classical classical α β f) (α a) d) ↔
    (¬ ∃ d, TendsTo classical classical f a d) := by
  apply not_congr
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨β.symm d, (transport_limit classical classical α β f a (β.symm d)).mp ?_⟩
    simpa [GK.convert] using hd
  · rintro ⟨d, hd⟩
    exact ⟨β d, (transport_limit classical classical α β f a d).mpr hd⟩

theorem reciprocal_pole {A B : Type*} (α : Scale A) (β : Scale B) :
    ¬ ∃ d, TendsTo α β (transport classical classical α β (fun x => x⁻¹)) (α 0) d := by
  rw [no_limit_transport]
  rintro ⟨d, hd⟩
  change Tendsto (fun x : ℝ => x⁻¹) (𝓝[≠] 0) (𝓝 d) at hd
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_inv_nhdsGT_zero d
    (hd.mono_left (nhdsWithin_mono _ (fun x hx => (show 0 < x from hx).ne')))

/-- Changing a scale but keeping the numerical formula is a different operation.
The supplied reciprocal scale is discontinuous at zero in the usual topology. -/
theorem harmonic_distinction :
    HasD classical harmonic (fun x : ℝ => x⁻¹) 1 0 ∧
    ¬ ∃ d, TendsTo classical harmonic
      (transport classical classical classical harmonic (fun x : ℝ => x⁻¹)) 0 d :=
  ⟨harmonic_derivative_at_zero.1, reciprocal_pole _ _⟩

end CrossMath.Units
