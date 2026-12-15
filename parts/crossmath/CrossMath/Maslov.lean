import Mathlib.Algebra.Tropical.Basic
import GrossmanKatz.Scales
import GrossmanKatz.Arithmetic

/-!
# The Maslov limit from Grossman–Katz power generators

Use ordinary logarithms on the **positive part** of each signed power arithmetic.
The convergence statements concern h approaching zero from above. The expressions
at h = 0 obtained by Lean's total division play no part. The log-sum-exp estimate
is uniform in the data. A separate result handles arbitrary finite circuits.
-/

noncomputable section
namespace CrossMath.Maslov
open Real Filter Topology

def soft (h x y : ℝ) : ℝ := h * log (exp (x/h) + exp (y/h))

/-- Ordinary log conjugates GK addition in the power arithmetic to Maslov addition. -/
theorem power_add_log {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    log (GK.add (GK.power h hh.ne') (exp x) (exp y)) = soft h x y := by
  rw [GK.add, GK.power_symm]
  simp only [GK.power_apply, GK.signedPow_of_nonneg _ (exp_pos _).le,
    Real.rpow_def_of_pos (exp_pos _), log_exp, ← div_eq_mul_inv]
  rw [GK.signedPow_of_nonneg _ (by positivity), log_rpow (by positivity)]
  rfl

/-- The other operation is ordinary addition in log coordinates at every h. -/
theorem power_mul_log {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    log (GK.mul (GK.power h hh.ne') (exp x) (exp y)) = x + y := by
  rw [GK.power_mul, ← exp_add, log_exp]

/-- At positive temperature the map back to ordinary addition is exact. -/
theorem decode_soft {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    exp (soft h x y / h) = exp (x/h) + exp (y/h) := by
  rw [soft, mul_div_cancel_left₀ _ hh.ne', exp_log (by positivity)]

theorem soft_assoc {h : ℝ} (hh : 0 < h) (x y z : ℝ) :
    soft h (soft h x y) z = soft h x (soft h y z) := by
  apply (div_left_inj' hh.ne').mp
  apply Real.exp_injective
  simp only [decode_soft hh, add_assoc]

theorem soft_distrib {h : ℝ} (hh : 0 < h) (x y z : ℝ) :
    x + soft h y z = soft h (x+y) (x+z) := by
  apply (div_left_inj' hh.ne').mp
  apply Real.exp_injective
  rw [decode_soft hh, add_div, add_div, add_div, exp_add, exp_add, exp_add,
    decode_soft hh, mul_add]

def finiteSoft {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) : ℝ :=
  h * log (∑ i ∈ s, exp (x i / h))

/-- One term realizes the maximum and no term exceeds it. -/
theorem finite_bounds {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) {h : ℝ} (hh : 0 < h) :
    s.sup' hs x ≤ finiteSoft s x h ∧
    finiteSoft s x h ≤ s.sup' hs x + h * log (s.card : ℝ) := by
  let M := s.sup' hs x
  let S := ∑ i ∈ s, exp (x i / h)
  have hlo : exp (M / h) ≤ S := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs x
    unfold M S
    rw [he]
    exact Finset.single_le_sum (f := fun j => exp (x j / h)) (fun j _ => (exp_pos _).le) hi
  have hhi : S ≤ (s.card : ℝ) * exp (M/h) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul s _ _ fun i hi =>
      exp_le_exp.mpr (div_le_div_of_nonneg_right (Finset.le_sup' x hi) hh.le)
  have hn : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  constructor
  · have hh' := mul_le_mul_of_nonneg_left (log_le_log (exp_pos _) hlo) hh.le
    rw [log_exp, mul_div_cancel₀ _ hh.ne'] at hh'
    exact hh'
  · have hh' := mul_le_mul_of_nonneg_left (log_le_log ((exp_pos _).trans_le hlo) hhi) hh.le
    rw [log_mul hn.ne' (exp_pos _).ne', log_exp, mul_add,
      mul_div_cancel₀ _ hh.ne', add_comm] at hh'
    exact hh'

theorem finite_limit {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Tendsto (finiteSoft s x) (𝓝[>] (0 : ℝ)) (𝓝 (s.sup' hs x)) := by
  have hu : Tendsto (fun h : ℝ => s.sup' hs x + h * log s.card) (𝓝[>] 0)
      (𝓝 (s.sup' hs x)) := by
    simpa using (tendsto_const_nhds (x := s.sup' hs x)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (log s.card) :
      Tendsto (fun h : ℝ => h * log s.card) (𝓝[>] 0) (𝓝 (0 * log s.card)))
  exact tendsto_const_nhds.squeeze' hu
    (eventually_mem_nhdsWithin.mono fun _ hh => (finite_bounds hs x hh).1)
    (eventually_mem_nhdsWithin.mono fun _ hh => (finite_bounds hs x hh).2)

theorem bounds {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    max x y ≤ soft h x y ∧ soft h x y ≤ max x y + h * log 2 := by
  let f : Bool → ℝ := fun b => if b then x else y
  have hm : Finset.univ.sup' Finset.univ_nonempty f = max x y := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      cases i <;> simp [f]
    · exact max_le (Finset.le_sup' f (Finset.mem_univ true))
        (Finset.le_sup' f (Finset.mem_univ false))
  have h' := finite_bounds Finset.univ_nonempty f hh
  rw [hm] at h'
  simpa [finiteSoft, soft, f, Fintype.sum_bool, add_comm] using h'

/-- The additive error bound cannot be reduced uniformly, even on a bounded set. -/
theorem diagonal {h : ℝ} (hh : 0 < h) (x : ℝ) :
    soft h x x = x + h * log 2 := by
  rw [soft, ← two_mul, log_mul (by norm_num) (exp_pos _).ne', log_exp, mul_add,
    mul_div_cancel₀ _ hh.ne', add_comm]

theorem limit_moving {x y : ℝ → ℝ} {a b : ℝ}
    (hx : Tendsto x (𝓝[>] 0) (𝓝 a)) (hy : Tendsto y (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun h => soft h (x h) (y h)) (𝓝[>] 0) (𝓝 (max a b)) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu := (hx.max hy).add (ht.mul_const (log 2))
  rw [zero_mul, add_zero] at hu
  exact (hx.max hy).squeeze' hu
    (eventually_mem_nhdsWithin.mono fun h hh => (bounds hh (x h) (y h)).1)
    (eventually_mem_nhdsWithin.mono fun h hh => (bounds hh (x h) (y h)).2)

theorem maslov_limit (x y : ℝ) :
    Tendsto (fun h => soft h x y) (𝓝[>] 0) (𝓝 (max x y)) :=
  limit_moving tendsto_const_nhds tendsto_const_nhds

/-- A limit stated directly on the supplied GK arithmetic. -/
theorem gk_limit (x y : ℝ) :
    Tendsto (fun h : ℝ => if hh : 0 < h then
      log (GK.add (GK.power h hh.ne') (exp x) (exp y)) else 0)
      (𝓝[>] 0) (𝓝 (max x y)) := by
  refine (maslov_limit x y).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [dif_pos (show 0 < h from hh), power_add_log (show 0 < h from hh)]

/-- Finite subtraction-free expressions on real log inputs. -/
inductive Expr (ι : Type*) where
  | input (i : ι)
  | const (c : ℝ)
  | plus (a b : Expr ι)
  | times (a b : Expr ι)

def Expr.eval {ι : Type*} (op : ℝ → ℝ → ℝ) (x : ι → ℝ) : Expr ι → ℝ
  | .input i => x i
  | .const c => c
  | .plus a b => op (eval op x a) (eval op x b)
  | .times a b => eval op x a + eval op x b

theorem Expr.limit {ι : Type*} (p : Expr ι) (x : ι → ℝ) :
    Tendsto (fun h => p.eval (soft h) x) (𝓝[>] 0) (𝓝 (p.eval max x)) := by
  induction p with
  | input | const => exact tendsto_const_nhds
  | plus _ _ ha hb => exact limit_moving ha hb
  | times _ _ ha hb => exact ha.add hb

/-- No global change of GK coordinates can have idempotent addition. -/
theorem no_idempotent_scale {A : Type*} (g : GK.Scale A) :
    ¬ ∀ x, GK.add g x x = x := by
  intro H
  have h := H (g 1)
  simp [GK.add] at h

/-- Mathlib uses min-plus. Negation identifies it with max-plus.
The adjoined top represents negative infinity before negation. -/
def toTropical (x : ℝ) : Tropical (WithTop ℝ) := Tropical.trop (↑(-x))

theorem toTropical_injective : Function.Injective toTropical := by
  intro x y heq
  exact neg_injective (WithTop.coe_injective (Tropical.trop_injective heq))

theorem toTropical_max (x y : ℝ) :
    toTropical (max x y) = toTropical x + toTropical y := by
  have h : -(max x y) = min (-x) (-y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
    · rw [max_eq_left h, min_eq_left (neg_le_neg h)]
  rw [toTropical, h, WithTop.coe_min, Tropical.trop_min]
  rfl

theorem toTropical_add (x y : ℝ) :
    toTropical (x+y) = toTropical x * toTropical y := by
  rw [toTropical, neg_add, WithTop.coe_add, Tropical.trop_add]
  rfl

theorem toTropical_zero : toTropical 0 = 1 := by
  simp [toTropical]

/-- Evaluate the same expression directly in Mathlib's tropical semiring. -/
def Expr.tropical {ι : Type*} (x : ι → ℝ) : Expr ι → Tropical (WithTop ℝ)
  | .input i => toTropical (x i)
  | .const c => toTropical c
  | .plus a b => tropical x a + tropical x b
  | .times a b => tropical x a * tropical x b

theorem Expr.limit_in_mathlib {ι : Type*} (p : Expr ι) (x : ι → ℝ) :
    ∃ l, Tendsto (fun h => p.eval (soft h) x) (𝓝[>] 0) (𝓝 l) ∧
      toTropical l = p.tropical x := by
  refine ⟨p.eval max x, p.limit x, ?_⟩
  induction p with
  | input | const => rfl
  | plus _ _ ha hb => rw [eval, toTropical_max, ha, hb, tropical]
  | times _ _ ha hb => rw [eval, toTropical_add, ha, hb, tropical]

end CrossMath.Maslov
