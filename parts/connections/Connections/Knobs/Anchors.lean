import Connections.ExactChart
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Several roots as anchors

Assume k != 0 and a nonempty finite set of distinct roots. For the field
k times the product of x minus each root, weight each log distance by
the reciprocal slope at its root. Interpolating one gives partial fractions:
the sum has derivative 1/f and runs at unit speed along solutions off the roots.
The formulas match the logistic and artanh cases of ExactChart.
We do not invert the sum, handle repeated roots or continue across roots.
This is textbook material (standard; no source cited here).
-/

noncomputable section
namespace Connections.Knobs
open Lagrange

/-- The field k times the product of x - a over the roots a in s. -/
def anchorField (s : Finset Real) (k x : Real) :=
  k * s.prod (fun a => x - a)

/-- Sum the logarithms of distances to the roots with nodal weights divided by k.
Real.log already takes the absolute value of a negative argument. -/
def anchorChart (s : Finset Real) (k x : Real) :=
  s.sum (fun a => nodalWeight s id a / k * Real.log (x - a))

/-- The weight of a root is the reciprocal of the field's slope there.
(For k = 0 both sides are 0, by Lean's convention 1/0 = 0.) -/
theorem anchor_weight {s : Finset Real} (k : Real) {a : Real} (ha : Membership.mem s a) :
    nodalWeight s id a / k = 1 / deriv (anchorField s k) a := by
  -- Differentiate the polynomial before evaluating at the root.
  have h := ((nodal s id).hasDerivAt a).const_mul k
  simp only [eval_nodal, id_eq] at h
  rw [show deriv (anchorField s k) a = _ from h.deriv,
    nodalWeight_eq_eval_derivative_nodal ha]
  simp [div_eq_mul_inv, mul_comm]

/-- Away from all anchors the logarithmic sum has derivative reciprocal to the field. -/
theorem anchors_exact {s : Finset Real} (hs : s.Nonempty) {k : Real} (hk : Ne k 0) :
    IsExactChart (anchorField s k) (anchorChart s k) (fun x => forall a, Membership.mem s a -> Ne x a) where
  ne_zero x hx := mul_ne_zero hk (Finset.prod_ne_zero_iff.mpr fun a ha =>
    sub_ne_zero_of_ne (hx a ha))
  hasDerivAt x hx := by
    -- Interpolating one gives the numerator of the partial fractions.
    have h := eval_interpolate_not_at_node (v := id) (1 : Real -> Real) (x := x) hx
    rw [interpolate_one Function.injective_id.injOn hs, Polynomial.eval_one, eval_nodal] at h
    simp only [id_eq, Pi.one_apply, mul_one] at h
    have hn : Ne (s.prod (fun a => x - a)) 0 := Finset.prod_ne_zero_iff.mpr
      (fun a ha => sub_ne_zero_of_ne (hx a ha))
    -- Match each summand with the derivative of its logarithm.
    have e : 1 / anchorField s k x =
        s.sum (fun a => nodalWeight s id a / k * (1 / (x - a))) := by
      apply (div_eq_iff (mul_ne_zero hk hn)).mpr
      refine h.trans ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      field_simp
    rw [e]
    exact HasDerivAt.fun_sum (A := fun a u => nodalWeight s id a / k * Real.log (u - a))
      fun a ha => (((hasDerivAt_id' x).sub_const a).log
        (sub_ne_zero_of_ne (hx a ha))).const_mul _

/-- The chart moves at unit speed whenever a solution avoids the roots. -/
theorem anchors_speed {s : Finset Real} (hs : s.Nonempty) {k : Real} (hk : Ne k 0)
    {y : Real -> Real} {t : Real} (hx : forall a, Membership.mem s a -> Ne (y t) a)
    (hy : HasDerivAt y (anchorField s k (y t)) t) :
    HasDerivAt (fun u => anchorChart s k (y u)) 1 t :=
  (anchors_exact hs hk).hasDerivAt_comp hx hy

/-- For roots 0 and 1 and k = -1, the formulas match isExactChart_logistic on (0,1). -/
theorem anchors_logistic {x : Real} (h : 0 < x) (h' : x < 1) :
    anchorField {0, 1} (-1) x = x * (1 - x) /\
    anchorChart {0, 1} (-1) x = Real.log (x / (1 - x)) := by
  rw [Real.log_div h.ne' (sub_pos.mpr h').ne', show 1 - x = -(x - 1) by ring,
    Real.log_neg_eq_log]
  constructor <;> norm_num [anchorField, anchorChart, Finset.erase_insert_of_ne, nodalWeight] <;> ring

/-- For roots -1 and 1 and k = -1, the formulas match isExactChart_artanh on (-1,1). -/
theorem anchors_artanh {x : Real} (h : -1 < x) (h' : x < 1) :
    anchorField {-1, 1} (-1) x = 1 - x ^ 2 /\
    anchorChart {-1, 1} (-1) x = Real.artanh x := by
  rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self (show Membership.mem (Set.Ioo (-1) 1) x from
    And.intro h h')), Real.log_div (by linarith) (sub_pos.mpr h').ne',
    show 1 - x = -(x - 1) by ring, Real.log_neg_eq_log, add_comm 1 x]
  constructor <;> norm_num [anchorField, anchorChart, Finset.erase_insert_of_ne, nodalWeight, sub_neg_eq_add] <;> ring

end Connections.Knobs
