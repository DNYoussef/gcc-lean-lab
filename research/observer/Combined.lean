import Arrivals
import QuantumInfo
import Cuts
import RelativityInfo

/-! The inputs are classical records of specified scalar predictions.
A product slot reports an expectation with a promised error bar. This
does not assert that one stochastic sample equals its expectation.
Joint slots can use fresh states or a retained classical outcome. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Combined
open Observer.Arrivals Observer.Records QuantumInfo Matrix Discovery.Cuts
variable {I : Type} [DecidableEq I]

def reading (joint : I -> Bool) (A B : I -> Rebit) (b : Bool) (i : I) : Real :=
  if joint i then trace (rho b * effect true)
  else trace (rho b * kroneckerMap (fun x y => x * y) (A i) (B i))

/-- Among the reports that have reached this observer, exactly the joint
slots with disjoint error bars count towards a guaranteed distinction. -/
theorem accessible_joint [Fintype I] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace Real V] (src : I -> Prod Real V) (p : Prod Real V)
    (joint : I -> Bool) (A B : I -> Rebit) (hA : forall i, (A i).IsSymm)
    (err : I -> Real) (he : forall i, 0 <= err i) (e t : Nat) :
    Not (ambiguous (available src p) (reading joint A B true)
      (reading joint A B false) err e t) <->
    e + 2*t < ((available src p).filter (fun i => joint i = true /\ 2 * err i < 1)).card := by
  rw [threshold _ _ _ _ e t he, not_le]
  have eq : separated (available src p) (reading joint A B true)
      (reading joint A B false) err =
      (available src p).filter (fun i => joint i = true /\ 2 * err i < 1) := by
    ext i
    cases h : joint i
    . have hn : Not (2 * err i < 0) := not_lt.mpr (by linarith [he i])
      simp [separated, reading, h, product_statistics _ _ _ (hA i), hn]
    . simp [separated, reading, h, joint_statistics]
  rw [eq]

/-- The minimum cut profiles agree. A single calibrated voltage reading
with closed absolute error bars separates exactly below 1/24. -/
theorem voltage (a b eps : Real) (ha : measured 3 a) (hb : measured 4 b)
    (he : 0 <= eps) :
    profile 3 = profile 4 /\
      (Not (ambiguous ({0} : Finset Nat) (fun _ => a) (fun _ => b)
        (fun _ => eps) 0 0) <-> eps < 1 / 24) := by
  refine And.intro example_pair.1 ?_
  rw [measured_iff (by norm_num : (0 : Real) < 3)] at ha
  rw [measured_iff (by norm_num : (0 : Real) < 4)] at hb
  rw [threshold _ _ _ _ 0 0 (fun _ => he)]
  by_cases h : eps < 1 / 24
  . have gap : 2 * eps < abs (a - b) := by rw [ha,hb]; norm_num; linarith
    simp [separated, gap]
    simpa using h
  . have gap : Not (2 * eps < abs (a - b)) := by rw [ha,hb]; norm_num; linarith
    simp [separated, gap]
    simpa using h

end Observer.Combined
#print axioms Observer.Combined.accessible_joint
#print axioms Observer.Combined.voltage
