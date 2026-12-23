import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- Rational minorant from SG-Attainment, page 1, expanded in x = (1+z)/(1-z). -/
noncomputable section
namespace SGAttainment
open Set
set_option autoImplicit false
set_option maxHeartbeats 2000000

def bound (x : Real) : Real :=
  (x-1)*(43*x^4 + 68*x^3 + 98*x^2 + 28*x + 3)/(15*x*(x+1)^4)

def err (x : Real) := Real.log x - bound x

def slope (x : Real) := (x-1)^5*(5*x+1)/(5*x^2*(x+1)^5)

lemma slope_eq {x : Real} (hx : 0 < x) : HasDerivAt err (slope x) x := by
  have d := hasDerivAt_id' x
  have dn := (d.sub_const 1).mul (((((d.pow 4).const_mul 43).add
    ((d.pow 3).const_mul 68)).add ((d.pow 2).const_mul 98)).add (d.const_mul 28) |>.add_const 3)
  have dd := (d.const_mul 15).mul ((d.add_const 1).pow 4)
  have h : Not (15*x*(x+1)^4 = 0) := by positivity
  convert (Real.hasDerivAt_log hx.ne').sub (dn.div dd h) using 1
  simp only [slope, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

theorem log_bound {x : Real} (hx : 0 < x) : bound x <= Real.log x := by
  have dc : ContinuousOn err (Ioi (0:Real)) := fun _ h => (slope_eq h).continuousAt.continuousWithinAt
  have e1 : err 1 = 0 := by norm_num [err, bound]
  change 0 < x at hx
  suffices h : 0 <= err x from sub_nonneg.mp h
  rcases le_total x 1 with h | h
  case inl =>
    have a : AntitoneOn err (Ioc (0:Real) 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
        (dc.mono Ioc_subset_Ioi_self) (f' := slope)
      . exact fun _ hy => (slope_eq (interior_subset hy).1).hasDerivWithinAt
      . intro y hy
        have p : 0 < y := (interior_subset hy).1
        have q : y <= 1 := (interior_subset hy).2
        unfold slope
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
        rw [show (5:Nat) = 4+1 by rfl, pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr q)
    rw [<- e1]; exact a (And.intro hx h) (And.intro zero_lt_one le_rfl) h
  case inr =>
    have a : MonotoneOn err (Ici (1:Real)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (dc.mono (Ici_subset_Ioi.mpr zero_lt_one)) (f' := slope)
      . exact fun _ hy => (slope_eq (lt_of_lt_of_le zero_lt_one (interior_subset hy))).hasDerivWithinAt
      . intro y hy
        have q : 1 <= y := interior_subset hy
        have p := sub_nonneg.mpr q
        have r := zero_lt_one.trans_le q
        unfold slope
        positivity
    rw [<- e1]; exact a (show (1:Real) <= 1 from le_rfl) h h

#print axioms log_bound
end SGAttainment
