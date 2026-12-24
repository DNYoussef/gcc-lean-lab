import Connections.ExactChart
import Mathlib.Tactic.FieldSimp

/- Use the chart already checked in the lab, with exactly the capacity
   and growth convention of the offline pilot. All results are over reals. -/
namespace SaturationAndOdds
noncomputable section

def odds (p : Real) := p / (1-p)
def update (r p : Real) := r*p / (r*p + (1-p))

theorem advance {k s t : Real} {y : Real -> Real}
    (hk : 0 < k) (hst : s <= t)
    (path : forall x, s <= x -> x <= t -> 0 < y x / 2 /\ y x / 2 < 1 /\
       HasDerivAt y (k * y x * (2-y x)) x) :
    Real.log (odds (y t / 2)) - Real.log (odds (y s / 2)) = 2*k*(t-s) := by
  have nz : Ne (2*k) 0 := (mul_pos (by norm_num : (0:Real) < 2) hk).ne'
  have step := (Connections.isExactChart_logistic.const_mul nz).sub_eq
    (y := fun x => y x / 2) hst (by
      intro x left right
      have h := path x left right
      refine And.intro (And.intro h.1 h.2.1) ?_
      convert h.2.2.div_const 2 using 1
      ring)
  change Real.log (odds (y t / 2)) / (2*k) -
    Real.log (odds (y s / 2)) / (2*k) = t-s at step
  rw [<- sub_div, div_eq_iff nz] at step
  exact step.trans (mul_comm _ _)

theorem as_update {k s t : Real} {y : Real -> Real}
    (hk : 0 < k) (hst : s <= t)
    (path : forall x, s <= x -> x <= t -> 0 < y x / 2 /\ y x / 2 < 1 /\
       HasDerivAt y (k * y x * (2-y x)) x) :
    y t / 2 = update (Real.exp (2*k*(t-s))) (y s / 2) := by
  have e := congrArg Real.exp (advance hk hst path)
  have ps := (path s le_rfl hst).1
  have hs := (path s le_rfl hst).2.1
  have pt := (path t hst le_rfl).1
  have ht := (path t hst le_rfl).2.1
  have os : 0 < odds (y s / 2) := div_pos ps (sub_pos.mpr hs)
  have ot : 0 < odds (y t / 2) := div_pos pt (sub_pos.mpr ht)
  rw [Real.exp_sub, Real.exp_log ot, Real.exp_log os, div_eq_iff os.ne'] at e
  have hr := Real.exp_pos (2*k*(t-s))
  generalize Real.exp (2*k*(t-s)) = r at *
  generalize y t / 2 = q at *
  generalize y s / 2 = p at *
  rw [update, eq_div_iff (add_pos (mul_pos hr ps) (sub_pos.mpr hs)).ne']
  have hps := (sub_pos.mpr hs).ne'
  have hpt := (sub_pos.mpr ht).ne'
  unfold odds at e
  field_simp at e
  linarith

/- A nearby operation that the same translation cannot implement.
   Carrying half the probability would require a prior-dependent ratio.
   For a fixed event likelihood ratio r, the discrepancy is in log odds. -/
def discrepancy (r p : Real) :=
  |Real.log (odds (update r p) / odds (p/2))|

theorem carry_ratio {r p : Real} (hr : 0 < r) (hp : 0 < p) (hu : p < 1) :
    odds (update r p) / odds (p/2) = r*(2-p)/(1-p) := by
  have plus := (add_pos (mul_pos hr hp) (sub_pos.mpr hu)).ne'
  have left := (sub_pos.mpr hu).ne'
  have right : Ne (1-p/2) 0 := by linarith
  have half : Ne (p/2) 0 := by linarith
  unfold odds update
  have e : 1 - r*p / (r*p+(1-p)) = (1-p) / (r*p+(1-p)) := by
    field_simp
    ring
  rw [e]
  field_simp

theorem carry_minimax {r : Real} (hr : 1/3 <= r) :
    (forall p : Real, 1/3 <= p -> p <= 2/3 ->
      discrepancy (1/3) p <= Real.log (4/3)) /\
    Real.log (4/3) <= discrepancy r (2/3) := by
  constructor
  . intro p hp hu
    unfold discrepancy
    rw [carry_ratio (by norm_num) (by linarith) (by linarith)]
    have a : 0 < 1-p := by linarith
    have lo : 3/4 <= (1/3)*(2-p)/(1-p) := by
      field_simp
      linarith
    have hi : (1/3)*(2-p)/(1-p) <= 4/3 := by
      field_simp
      linarith
    apply abs_le.mpr
    constructor
    . rw [<- Real.log_inv, show Inv.inv (4/3 : Real) = 3/4 by norm_num]
      exact Real.log_le_log (by norm_num) lo
    . exact Real.log_le_log (lt_of_lt_of_le (by norm_num) lo) hi
  . unfold discrepancy
    rw [carry_ratio (by linarith) (by norm_num) (by norm_num)]
    have a : (4:Real)/3 <= r*(2-2/3)/(1-2/3) := by
      rw [show r*(2-2/3)/(1-2/3) = 4*r by ring]
      linarith
    exact le_trans (Real.log_le_log (by norm_num) a) (le_abs_self _)

end
end SaturationAndOdds

#print axioms SaturationAndOdds.advance
#print axioms SaturationAndOdds.as_update
#print axioms SaturationAndOdds.carry_ratio
#print axioms SaturationAndOdds.carry_minimax
