import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Squared distances after scaling a single coordinate by training spread. -/
namespace Connections.NoiseScale

/-- An interior midpoint has the same normalized margin in every bracket. -/
theorem midpoint (a b : Real) (h : a < b) :
    2 * min ((a+b)/2-a) (b-(a+b)/2) / (b-a) = 1 := by
  rw [min_eq_left (by linarith), div_eq_iff (sub_pos.mpr h).ne']
  ring

/-- Training deviations are already centered. The divisor can be the count
or the count minus one, kept fixed as the column is rescaled. -/
noncomputable def spread {I : Type} (s : Finset I) (d : I -> Real) (n : Real) :=
  Real.sqrt ((s.sum fun i => (d i)^2) / n)

theorem scaleSpread {I : Type} (s : Finset I) (d : I -> Real) (n k : Real)
    (hk : 0 < k) :
    spread s (fun i => k*d i) n = k * spread s d n := by
  unfold spread
  simp only [mul_pow, <- Finset.mul_sum, mul_div_assoc,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]

/-- The other coordinates contribute a fixed squared distance w. -/
noncomputable def cost (w q x sd : Real) := w + ((q-x)/sd)^2

/-- Apply the same offset and scale to query and training point.
The spread must be positive before using it to normalize distances. -/
theorem unchanged (w q x b k sd : Real) (hk : 0 < k) (hs : 0 < sd) :
    cost w (b+k*q) (b+k*x) (k*sd) = cost w q x sd := by
  have h : (b+k*q-(b+k*x))/(k*sd) = (q-x)/sd := by
    field_simp
    ring
  unfold cost
  rw [h]

/-- Every minimizer is preserved, including ties. -/
theorem nearest {I : Type} (w x : I -> Real) (q b k sd : Real)
    (hk : 0 < k) (hs : 0 < sd) (i : I) :
    (forall j, cost (w i) (b+k*q) (b+k*x i) (k*sd) <=
               cost (w j) (b+k*q) (b+k*x j) (k*sd)) <->
    (forall j, cost (w i) q (x i) sd <= cost (w j) q (x j) sd) := by
  simp only [unchanged _ _ _ _ _ _ hk hs]

/-- Two training observations, centered at 1-k, have population spread k. -/
theorem twoSpread (k : Real) (hk : 0 < k) :
    Real.sqrt ((((1-2*k)-(1-k))^2 + (1-(1-k))^2)/2) = k := by
  rw [show (((1-2*k)-(1-k))^2 + (1-(1-k))^2)/2 = k^2 by ring]
  exact Real.sqrt_sq hk.le

/-- Dropping the coordinate prefers the first observation. Keeping even
an arbitrarily small positive spread strictly prefers the second. -/
theorem reversal (k : Real) (hk : 0 < k) :
    (1:Real)/4 < 9/4 /\ cost (9/4) 1 1 k < cost (1/4) 1 (1-2*k) k := by
  have h : (1-(1-2*k))/k = 2 := by
    rw [div_eq_iff hk.ne']
    ring
  unfold cost
  rw [h]
  norm_num

/-- Center a raw column on the arithmetic mean of the training set. -/
noncomputable def center {I : Type} (s : Finset I) (x : I -> Real) (i : I) :=
  x i - s.sum x / (s.card : Real)

theorem centerAffine {I : Type} (s : Finset I) (x : I -> Real)
    (b k : Real) (hne : s.Nonempty) :
    center s (fun j => b+k*x j) = fun j => k*center s x j := by
  have hc : Ne (s.card : Real) 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  funext j
  unfold center
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, <- Finset.mul_sum]
  field_simp
  ring

/-- Fit both spreads from the actual training columns. The training set
may be a subset of the candidate indices. Both must use the same divisor n. -/
theorem nearestFitted {I : Type} (s : Finset I) (w x : I -> Real) (q b k n : Real)
    (hne : s.Nonempty) (hk : 0 < k) (hs : 0 < spread s (center s x) n) (i : I) :
    (forall j, cost (w i) (b+k*q) (b+k*x i) (spread s (center s (fun t => b+k*x t)) n) <=
               cost (w j) (b+k*q) (b+k*x j) (spread s (center s (fun t => b+k*x t)) n)) <->
    (forall j, cost (w i) q (x i) (spread s (center s x) n) <=
               cost (w j) q (x j) (spread s (center s x) n)) := by
  rw [centerAffine s x b k hne, scaleSpread s (center s x) n k hk]
  exact nearest w x q b k _ hk hs i

end Connections.NoiseScale
