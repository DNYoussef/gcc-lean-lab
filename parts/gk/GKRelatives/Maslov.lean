import GrossmanKatz
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Algebra.Tropical.Lattice

/-!
# Maslov dequantization

At temperature h>0, pull positive ordinary addition and multiplication
back through x ↦ exp(x/h). Positive multiplication becomes addition of
coordinates. Positive addition becomes a smooth maximum. The finite
temperature arithmetic is non-idempotent. The endpoint is a max-plus
semiring with its own zero, minus infinity.
-/
noncomputable section
open Filter Topology Finset
namespace GK.Maslov

def chart (h : ℝ) (hh : 0 < h) : Scale GK.Pos where
  toFun x := geometric (x / h)
  invFun y := h * geometric.symm y
  left_inv x := by simp [mul_div_cancel₀ _ hh.ne']
  right_inv y := by dsimp only; rw [mul_div_cancel_left₀ _ hh.ne', Equiv.apply_symm_apply]

def plus (h x y : ℝ) : ℝ :=
  h * Real.log (Real.exp (x / h) + Real.exp (y / h))

def posSum (x y : GK.Pos) : GK.Pos := ⟨x.val + y.val, add_pos x.property y.property⟩

variable {h : ℝ}

theorem chart_plus (hh : 0 < h) (x y : ℝ) :
    chart h hh (plus h x y) = posSum (chart h hh x) (chart h hh y) := by
  apply Subtype.ext
  change Real.exp (h * Real.log (Real.exp (x/h) + Real.exp (y/h)) / h) = _
  rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_log (by positivity)]
  rfl

theorem chart_mul (hh : 0 < h) (x y : ℝ) :
    (chart h hh (x+y)).val = (chart h hh x).val * (chart h hh y).val := by
  change Real.exp ((x+y)/h) = Real.exp (x/h) * Real.exp (y/h)
  rw [add_div, Real.exp_add]

/-- GK addition on the positive realm of this chart is ordinary multiplication. -/
theorem generated_add (hh : 0 < h) (x y : GK.Pos) :
    (GK.add (chart h hh) x y).val = x.val * y.val := by
  rw [GK.add, chart_mul hh, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem plus_assoc (hh : 0 < h) (x y z : ℝ) :
    plus h (plus h x y) z = plus h x (plus h y z) := by
  apply (chart h hh).injective
  simp only [chart_plus hh]
  exact Subtype.ext (add_assoc _ _ _)

theorem plus_comm (h x y : ℝ) : plus h x y = plus h y x := by
  rw [plus, plus, add_comm]

theorem plus_shift (hh : 0 < h) (x y z : ℝ) :
    plus h (x+z) (y+z) = plus h x y + z := by
  apply (chart h hh).injective
  apply Subtype.ext
  rw [chart_plus hh, chart_mul hh, chart_plus hh]
  simp only [posSum, chart_mul hh, add_mul]

theorem plus_bounds (hh : 0 < h) (x y : ℝ) :
    max x y ≤ plus h x y ∧ plus h x y ≤ max x y + h * Real.log 2 := by
  have hx := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left x y) hh.le)
  have hy := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right x y) hh.le)
  let S := Real.exp (x/h) + Real.exp (y/h)
  have hs : 0 < S := by unfold S; positivity
  have hlow : Real.exp (max x y / h) ≤ S := by
    unfold S
    rcases le_total x y with hxy|hyx
    · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hhigh : S ≤ Real.exp (max x y / h) * 2 := by unfold S; linarith
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) hlow) hh.le
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_log hs hhigh) hh.le
  rw [Real.log_exp, mul_div_cancel₀ _ hh.ne'] at hl
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp,
      mul_add, mul_div_cancel₀ _ hh.ne'] at hu
  exact ⟨hl,hu⟩

theorem dequantize (x y : ℝ) : Tendsto (fun h => plus h x y) (𝓝[>] 0) (𝓝 (max x y)) := by
  have hu : Tendsto (fun h : ℝ => max x y + h * Real.log 2) (𝓝[>] 0) (𝓝 (max x y)) :=
    by simpa using (continuous_const.add (continuous_id.mul continuous_const) :
      Continuous (fun h : ℝ => max x y + h * Real.log 2)).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (eventually_mem_nhdsWithin.mono (fun _ hh => (plus_bounds hh x y).1))
    (eventually_mem_nhdsWithin.mono (fun _ hh => (plus_bounds hh x y).2))

section Finite

variable {ι : Type*} {s : Finset ι}

/-- Logarithmic partition sum used for a finite family of scores. -/
def smoothMax (h : ℝ) (s : Finset ι) (f : ι → ℝ) :=
  h * Real.log (∑ i ∈ s, Real.exp (f i / h))

theorem finite_bounds (hh : 0 < h) (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs f ≤ smoothMax h s f ∧
    smoothMax h s f ≤ s.sup' hs f + h * Real.log s.card := by
  let m := s.sup' hs f
  let Z := ∑ i ∈ s, Real.exp (f i / h)
  have hlow : Real.exp (m/h) ≤ Z := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hs f
    unfold m
    rw [he]
    exact Finset.single_le_sum (f := fun i => Real.exp (f i/h)) (fun _ _ => (Real.exp_pos _).le) hi
  have hhigh : Z ≤ s.card * Real.exp (m/h) := by
    calc
      _ ≤ ∑ _i ∈ s, Real.exp (m/h) := Finset.sum_le_sum fun i hi =>
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Finset.le_sup' f hi) hh.le)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) hlow) hh.le
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_log ((Real.exp_pos _).trans_le hlow) hhigh) hh.le
  rw [Real.log_exp, mul_div_cancel₀ _ hh.ne'] at hl
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    mul_div_cancel₀ _ hh.ne', add_comm] at hu
  exact ⟨hl,hu⟩

theorem finite_limit (hs : s.Nonempty) (f : ι → ℝ) :
    Tendsto (fun h => smoothMax h s f) (𝓝[>] 0) (𝓝 (s.sup' hs f)) := by
  have hu : Tendsto (fun h : ℝ => s.sup' hs f + h * Real.log s.card) (𝓝[>] 0) (𝓝 (s.sup' hs f)) := by
    have hc : Continuous (fun h : ℝ => s.sup' hs f + h * Real.log s.card) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (eventually_mem_nhdsWithin.mono fun _ hh => (finite_bounds hh hs f).1)
    (eventually_mem_nhdsWithin.mono fun _ hh => (finite_bounds hh hs f).2)

end Finite

/-- Mathlib tropicalizes the minimum. Reversing the real order yields max-plus. -/
abbrev MaxPlus := Tropical (WithTop (OrderDual ℝ))

def ofReal (x : ℝ) : MaxPlus := Tropical.trop (↑(OrderDual.toDual x) : WithTop (OrderDual ℝ))

theorem ofReal_add (x y : ℝ) : ofReal x + ofReal y = ofReal (max x y) := by
  unfold ofReal
  rw [← Tropical.trop_min, ← WithTop.coe_min]
  rfl

theorem ofReal_mul (x y : ℝ) : ofReal x * ofReal y = ofReal (x + y) := by
  unfold ofReal
  rw [← Tropical.trop_add, ← WithTop.coe_add]
  rfl

theorem ofReal_zero : ofReal 0 = 1 := rfl

theorem finite_ne_zero (x : ℝ) : ofReal x ≠ 0 := by
  intro h
  have h' : (↑(OrderDual.toDual x) : WithTop (OrderDual ℝ)) = ⊤ :=
    Tropical.trop_injective h
  exact WithTop.coe_ne_top h'

theorem idempotent (z : MaxPlus) : z+z = z := by
  change Tropical.trop (Tropical.untrop z) + Tropical.trop (Tropical.untrop z) = _
  rw [← Tropical.trop_min, min_self]
  rfl

end GK.Maslov
