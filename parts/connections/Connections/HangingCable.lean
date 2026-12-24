import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cable state is its slope. The independent variable is horizontal position. -/
namespace Connections.HangingCable

noncomputable def field (k y : Real) := k * Real.sqrt (1 + y^2)

/-- At every real chart value, decode the state and apply the chain rule factor. -/
noncomputable def rate (k z : Real) :=
  field k (Real.sinh z) / Real.sqrt (1 + (Real.sinh z)^2)

theorem positive (y : Real) : 0 < Real.sqrt (1 + y^2) :=
  Real.sqrt_pos.mpr (by linarith [sq_nonneg y])

theorem constantRate (k z : Real) : rate k z = k := by
  unfold rate field
  exact (div_eq_iff (positive (Real.sinh z)).ne').mpr rfl

/-- The chart is differentiable even where the cable has zero slope. -/
theorem derivative {y : Real -> Real} {k x : Real}
    (h : HasDerivAt y (field k (y x)) x) :
    HasDerivAt (fun t => Real.arsinh (y t)) k x := by
  have a := (Real.hasDerivAt_arsinh (y x)).comp x h
  rw [mul_comm, <- div_eq_mul_inv] at a
  have b : field k (y x) / Real.sqrt (1 + (y x)^2) = k := by
    simpa only [rate, Real.sinh_arsinh] using constantRate k (Real.arsinh (y x))
  rw [b] at a
  exact a

noncomputable def middle (k z h : Real) := z + h/2 * rate k z

/-- Explicit midpoint in the new state, followed by physical decoding. -/
noncomputable def advance (k y h : Real) :=
  Real.sinh (Real.arsinh y + h * rate k (middle k (Real.arsinh y) h))

variable {y : Real -> Real} {a b k : Real}

/-- Any trajectory satisfying the cable law on the closed interval has this endpoint. -/
theorem endpoint (hab : a <= b)
    (sol : forall t, a <= t -> t <= b -> HasDerivAt y (field k (y t)) t) :
    advance k (y a) (b-a) = y b := by
  simp only [advance, constantRate]
  rcases eq_or_lt_of_le hab with h | h
  . subst b
    simp
  let z (t : Real) := Real.arsinh (y t)
  have cont : ContinuousOn z (Set.Icc a b) :=
    fun t ht => (derivative (sol t ht.1 ht.2)).continuousAt.continuousWithinAt
  have point := exists_hasDerivAt_eq_slope z (fun _ => k) h cont
    (fun t ht => derivative (sol t ht.1.le ht.2.le))
  cases point
  rename_i t ht
  have eq := (eq_div_iff (sub_pos.mpr h).ne').mp ht.2
  have step : z a + (b-a)*k = z b := by linarith
  change Real.sinh (z a + (b-a)*k) = y b
  rw [step]
  exact Real.sinh_arsinh _

/-- Physical guard bounds on the trajectory also hold at the decoded predictor. -/
theorem guarded {lo hi : Real} (hab : a <= b)
    (sol : forall t, a <= t -> t <= b -> HasDerivAt y (field k (y t)) t)
    (safe : forall t, a <= t -> t <= b -> lo <= y t /\ y t <= hi) :
    let m := Real.sinh (middle k (Real.arsinh (y a)) (b-a))
    lo <= m /\ m <= hi := by
  let t := a + (b-a)/2
  have l : a <= t := by unfold t; linarith
  have u : t <= b := by unfold t; linarith
  have h := endpoint l (fun x hx hxt => sol x hx (hxt.trans u))
  have d : t-a = (b-a)/2 := by unfold t; ring
  rw [d] at h
  simp only [advance, constantRate] at h
  simp only [middle, constantRate, h]
  exact safe t l u

/-- Starting the chart at zero gives the wrong endpoint for any nonzero initial slope. -/
theorem lostOffset (k y h : Real) (hy : Ne y 0) :
    Ne (Real.sinh (h*k)) (advance k y h) := by
  simp only [advance, constantRate]
  intro eq
  have e := Real.sinh_injective eq
  have z : Real.arsinh y = 0 := by linarith
  exact hy (by rw [<- Real.sinh_arsinh y, z, Real.sinh_zero])

end Connections.HangingCable
