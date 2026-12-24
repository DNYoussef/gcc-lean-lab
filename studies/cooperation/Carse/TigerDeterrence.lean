import Carse.Reading
import Carse.Foundations
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Carse.Alignment.Tiger

universe u v w

-- Two indistinguishable states give different results for the same action.
structure TigerPair (Z : Type u) (O : Type v) (A : Type w) where
  obs : Z -> O
  physStep : Z -> A -> Z
  z_bush : Z
  z_tiger : Z
  a_rash : A
  indist : obs z_bush = obs z_tiger
  diverges : Ne (physStep z_bush a_rash) (physStep z_tiger a_rash)

section
variable {Z : Type u} {O : Type v} {A : Type w} (T : TigerPair Z O A)

def TigerPair.toNature : NatureBackground Z where
  physStep z := T.physStep z T.a_rash

theorem natureNotDetermined {W X : Type} (T : TigerPair W X A) : Not (Carse.Determines T.obs T.toNature.physStep) :=
  Carse.lostDistinction (x := T.z_bush) (y := T.z_tiger) T.indist T.diverges

theorem observation_not_injective : Not (Function.Injective T.obs) := by
  intro h
  exact T.diverges (congrArg (fun z => T.physStep z T.a_rash) (h T.indist))

-- Even a predictor dedicated to this one action fails somewhere.
theorem no_exact_predictor :
    Not (exists predict : O -> Z,
      forall z, predict (T.obs z) = T.physStep z T.a_rash) := by
  intro h
  cases h with
  | intro predict exactAt =>
    apply T.diverges
    rw [<- exactAt T.z_bush, <- exactAt T.z_tiger, T.indist]
end

-- A nonconstant question about the result can still be predictable.
-- The first bit is visible and preserved. Only the second bit is hidden.
def twoBits : TigerPair (Prod Bool Bool) Bool Unit where
  obs := Prod.fst
  physStep := fun z _ => z
  z_bush := (false,false)
  z_tiger := (false,true)
  a_rash := ()
  indist := rfl
  diverges := by decide

theorem visible_question :
    Not (Function.Injective twoBits.obs) /\
    Ne (twoBits.obs (false,false)) (twoBits.obs (true,false)) /\
    (exists predict : Bool -> Bool, forall z,
      predict (twoBits.obs z) = (twoBits.physStep z twoBits.a_rash).1) := by
  exact And.intro (observation_not_injective twoBits)
    (And.intro Bool.false_ne_true (Exists.intro id (fun _ => rfl)))

section
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def U_rash (V L p q : K) : K := V - p*q*(V+L)
def U_probe (V L p q_low c_p d : K) : K := d*(V - p*q_low*(V+L)) - c_p

-- Exact without dividing, including zero or negative margins.
theorem raw_comparison (V L p q q_low c_p d : K) :
    U_rash V L p q < U_probe V L p q_low c_p d <->
      (1-d)*V + c_p < p*((q-d*q_low)*(V+L)) := by
  unfold U_rash U_probe
  constructor <;> intro h <;> linarith

theorem tiger_deterrence_threshold (V L p q q_low c_p d : K)
    (pos : 0 < (q-d*q_low)*(V+L)) :
    U_rash V L p q < U_probe V L p q_low c_p d <->
      ((1-d)*V + c_p) / ((q-d*q_low)*(V+L)) < p := by
  rw [raw_comparison]
  have cancel (a b : K) (hb : 0 < b) : a / b * b = a := by field_simp
  constructor
  . intro h
    apply lt_of_mul_lt_mul_right _ pos.le
    rw [cancel _ _ pos]
    exact h
  . intro h
    have ht := mul_lt_mul_of_pos_right h pos
    rw [cancel _ _ pos] at ht
    exact ht


-- p_both is the probability of the intersection. The four atom masses
-- are nonnegative and sum to one. Independence is not assumed.
structure RiskPair (R : Type u) [Field R] [LinearOrder R] where
  rival : R
  monitor : R
  both : R
  both_nonneg : 0 <= both
  rival_only : both <= rival
  monitor_only : both <= monitor
  neither : rival + monitor - both <= 1

def unionRisk (r : RiskPair K) : K := r.rival + r.monitor - r.both

theorem union_bounds (r : RiskPair K) :
    0 <= r.rival /\ r.rival <= unionRisk r /\ unionRisk r <= 1 := by
  exact And.intro (le_trans r.both_nonneg r.rival_only)
    (And.intro (by unfold unionRisk; linarith [r.monitor_only]) r.neither)

-- Both events use the same conditional loss model. Only the additional
-- probability outside the first event can move the decision across the cutoff.
theorem honeypot_artificial_tiger_deters (V L q q_low c_p d : K) (r : RiskPair K)
    (pos : 0 < (q-d*q_low)*(V+L))
    (before : r.rival <= ((1-d)*V+c_p) / ((q-d*q_low)*(V+L)))
    (monitor : ((1-d)*V+c_p) / ((q-d*q_low)*(V+L)) < r.monitor) :
    U_probe V L r.rival q_low c_p d <= U_rash V L r.rival q /\
    U_rash V L (unionRisk r) q < U_probe V L (unionRisk r) q_low c_p d := by
  constructor
  . exact le_of_not_gt (fun better =>
      not_lt_of_ge before ((tiger_deterrence_threshold _ _ _ _ _ _ _ pos).mp better))
  . apply (tiger_deterrence_threshold _ _ _ _ _ _ _ pos).mpr
    unfold unionRisk
    linarith [r.rival_only]
end

-- Exact rational arithmetic. Both payoffs beat zero, and delay wins.
theorem tiger_sample :
    ((1-(19/20 : Rat))*10 + 1/5) / ((4/5 - (19/20)*(1/10))*(10+100)) = 14/1551 /\
    (14/1551 : Rat) < 1/100 /\
    U_rash (10 : Rat) 100 (1/100) (4/5) = 228/25 /\
    U_probe (10 : Rat) 100 (1/100) (1/10) (1/5) (19/20) = 18391/2000 /\
    0 < U_rash (10 : Rat) 100 (1/100) (4/5) /\
    U_rash (10 : Rat) 100 (1/100) (4/5) <
      U_probe (10 : Rat) 100 (1/100) (1/10) (1/5) (19/20) := by
  norm_num [U_rash, U_probe]

end Carse.Alignment.Tiger

