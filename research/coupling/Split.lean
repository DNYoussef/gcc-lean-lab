import Collapse
import Mathlib.Data.Fintype.BigOperators

open Finset Real UniformNetwork
noncomputable section
namespace EntropyTransport
set_option autoImplicit false

variable {I : Type} [Fintype I]

/-- The auxiliary Boolean splits each atom, without changing its field. -/
def weights (p w : I -> Real) (i : Prod I Bool) :=
  p i.1 * (if i.2 then w i.1 else 1-w i.1)

def label (x y : Real) (i : Prod I Bool) := if i.2 then x else y
def lift (F : I -> Real) (i : Prod I Bool) := F i.1

def leftMass (p w : I -> Real) := univ.sum (fun i => p i*w i)

private theorem split_sum (p w : I -> Real) (h : Prod I Bool -> Real) :
    univ.sum (fun i => weights p w i * h i) =
    univ.sum (fun i => p i * (w i*h (i,true) + (1-w i)*h (i,false))) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [weights]
  ring

theorem preserve (p w F : I -> Real) :
    entropy (weights p w) (lift F) = entropy p F := by
  have eq (h : Real -> Real) :
      univ.sum (fun i => weights p w i * h (lift F i)) =
      univ.sum (fun i => p i * h (F i)) := by
    rw [split_sum p w (fun i => h (lift F i))]
    apply sum_congr rfl
    intro i _
    simp only [lift]
    ring
  unfold entropy moment
  rw [eq (fun t => t^2*log (t^2)), eq (fun t => t^2)]

theorem split_roots (p w : I -> Real) (one : univ.sum p = 1) (x y : Real) :
    Roots (weights p w) (label x y) (leftMass p w) x y := by
  intro h
  rw [split_sum p w (fun i => h (label x y i)), <- one]
  unfold leftMass
  rw [<- sum_sub_distrib, sum_mul, sum_mul, <- sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [label, one]
  ring

/-- Tree vertices can use deterministic labels, other vertices a coin.
    A mean squared cost upper bound can be supplied pointwise. -/
theorem split_cost (p w F bound : I -> Real) (hp : forall i, 0 <= p i)
    (x y : Real) (h : forall i, w i*(F i-x)^2+(1-w i)*(F i-y)^2 <= bound i) :
    moment (weights p w) (fun i => lift F i - label x y i) <=
      univ.sum (fun i => p i*bound i) := by
  unfold moment
  rw [split_sum p w (fun i => (lift F i - label x y i)^2)]
  apply sum_le_sum
  intro i _
  simpa [lift, label] using mul_le_mul_of_nonneg_left (h i) (hp i)

/-- Sufficient certificate using only the original vertex distribution.
    The graph and endpoint multiplier bounds are external assumptions. -/
theorem from_vertices {n : Nat} {L L0 R Q a b : Real} {f : Nat -> Real}
    (p w F bound : I -> Real) (hp : forall i, 0 <= p i) (one : univ.sum p = 1)
    (coin : forall i, And (0 <= w i) (w i <= 1))
    (ha : 0 < a) (hf : forall i, And (a <= F i) (F i <= b))
    (hx : And (a <= f 0) (f 0 <= b)) (hy : And (a <= f n) (f n <= b))
    (mass : leftMass p w = 1/1024) (ref : 6*(1/1024) <= 4*L0)
    (localCost : forall i, w i*(F i-f 0)^2+(1-w i)*(F i-f n)^2 <= bound i)
    (budget : 4*(b-a)^2 * univ.sum (fun i => p i*bound i) <= (L0/6)^2)
    (two : pair (1/1024) (f 0) (f n) <= 4*L0*(f 0-f n)^2)
    (pos : forall i, i <= n -> 0 < f i) (rest : 0 <= R)
    (norm : energy n f + R = 1) (attach : 4*R <= Q)
    (ord : entropy p F <= 4*L) :
    Estimates n L L0 (entropy p F) R Q f := by
  have h := split_roots p w one (f 0) (f n)
  rw [mass] at h
  have hsum : univ.sum (weights p w) = 1 := by
    simpa using h (fun _ => 1)
  have hp' (i : Prod I Bool) : 0 <= weights p w i := by
    unfold weights
    apply mul_nonneg (hp i.1)
    split
    . exact (coin i.1).1
    . exact sub_nonneg.mpr (coin i.1).2
  have hg (i : Prod I Bool) : And (a <= label (f 0) (f n) i) (label (f 0) (f n) i <= b) := by
    unfold label
    split
    . exact hx
    . exact hy
  have cost := (mul_le_mul_of_nonneg_left (split_cost p w F bound hp (f 0) (f n) localCost)
      (show 0 <= 4*(b-a)^2 by positivity)).trans budget
  rw [<- preserve p w F] at ord
  rw [<- preserve p w F]
  exact assemble (weights p w) (lift F) _ hp' hsum ha (fun i => hf i.1) hg h
    (by norm_num) (by norm_num) ref cost two pos rest norm attach ord

end EntropyTransport
#print axioms EntropyTransport.preserve
#print axioms EntropyTransport.split_roots
#print axioms EntropyTransport.split_cost
#print axioms EntropyTransport.from_vertices
