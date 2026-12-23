import Combined
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! When can one destructive readout serve two destinations?
Signal speed one, free propagation, no local processing delay.
This models a single physical meeting followed by classical fan-out. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Meeting
open Observer.Frames Observer.Records

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace Real V]

theorem travel (t u : Real) (a b : V) :
    reaches (t,a) (u,b) <-> Norm.norm (b-a) <= u-t := by
  exact light_cone _

def both (a b m : Prod Real V) := reaches a m /\ reaches b m
def serves (a b p q : Prod Real V) :=
  Exists fun m => both a b m /\ reaches m p /\ reaches m q

private theorem half (x z : V) (t : Real)
    (h : Norm.norm (z - x) <= t) (k : Norm.norm (z - -x) <= t) :
    Norm.norm x <= t := by
  have a := norm_sub_le (z - -x) (z - x)
  rw [show z - -x - (z - x) = HSMul.hSMul (2 : Real) x by rw [two_smul]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : Real) < 2)] at a
  linarith

/-- Earliest common fan-out deadline, allowing a meeting anywhere. -/
theorem deadline (x y : V) (T : Real) :
    serves (0,x) (0,-x) (T,y) (T,-y) <-> Norm.norm x + Norm.norm y <= T := by
  constructor
  . intro h
    cases h
    rename_i m hm
    cases m
    rename_i t z
    simp only [both,travel,sub_zero] at hm
    have a := half x z t hm.1.1 hm.1.2
    have b := half y z (T-t) (by rw [norm_sub_rev]; exact hm.2.1)
      (by rw [norm_sub_rev]; exact hm.2.2)
    linarith
  . intro h
    refine Exists.intro (Norm.norm x, (0 : V)) ?_
    simp [both, travel,sub_zero, norm_neg]
    linarith

/-- Delivering separate fresh preparations permits a different
measurement event at each destination. -/
theorem separate (x y : V) (T : Real) :
    (both (0,x) (0,-x) (T,y) /\ both (0,x) (0,-x) (T,-y)) <->
    max (Norm.norm (y-x)) (Norm.norm (y+x)) <= T := by
  simp only [both,travel,sub_zero,sub_neg_eq_add,
    show -y - x = -(y+x) by abel, show -y + x = -(y-x) by abel,
    norm_neg, max_le_iff]
  tauto

abbrev Plane := EuclideanSpace Real (Fin 2)
def horizontal : Plane := (EuclideanSpace.equiv (Fin 2) Real).symm ![3,0]
def vertical : Plane := (EuclideanSpace.equiv (Fin 2) Real).symm ![0,4]

/-- In a 3-4-5 configuration, separate meetings first work at time five.
One common meeting first works at time seven. -/
theorem example_deadlines (T : Real) :
    (serves (0,horizontal) (0,-horizontal) (T,vertical) (T,-vertical) <-> 7 <= T) /\
    ((both (0,horizontal) (0,-horizontal) (T,vertical) /\
      both (0,horizontal) (0,-horizontal) (T,-vertical)) <-> 5 <= T) := by
  rw [deadline,separate]
  norm_num [horizontal,vertical,EuclideanSpace.norm_eq,Fin.sum_univ_two,
    Real.norm_eq_abs]
  rw [show Real.sqrt 9 = 3 by rw [Real.sqrt_eq_cases]; norm_num,
      show Real.sqrt 16 = 4 by rw [Real.sqrt_eq_cases]; norm_num,
      show Real.sqrt 25 = 5 by rw [Real.sqrt_eq_cases]; norm_num]
  norm_num

end Observer.Meeting
#print axioms Observer.Meeting.deadline
#print axioms Observer.Meeting.separate
#print axioms Observer.Meeting.example_deadlines
