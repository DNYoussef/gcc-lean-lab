import Std

/-! A sharp lower bound for the triple intersection of three predicates on a common row set. -/

namespace Connections.Joint
open scoped Classical

-- Rows 0 through n-1. The three predicates include the tie rule.
abbrev Test := Nat -> Prop
noncomputable def count : Nat -> Test -> Nat
  | 0, _ => 0
  | n+1, p => count n p + if p n then 1 else 0

def allThree (A B C : Test) : Test := fun i => A i /\ B i /\ C i

/-- Each row contributes at most twice unless it meets all three tests. -/
theorem lower (n : Nat) (A B C : Test) :
    count n A + count n B + count n C <= 2*n + count n (allThree A B C) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    have iff3 : allThree A B C n <-> A n /\ B n /\ C n := Iff.rfl
    rw [iff3]
    by_cases a : A n <;> by_cases b : B n <;> by_cases c : C n <;>
      simp only [a,b,c, and_true, and_false, if_true, if_false] <;> omega

private theorem interval (n l r : Nat) :
    count n (fun i => l <= i /\ i < r) = min n r - l := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,ih]; split <;> omega

private theorem outside (n l r : Nat) (ok : l <= r) :
    count n (fun i => i < l \/ r <= i) = min n l + (n-r) := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,ih]; split <;> omega

private theorem same (n : Nat) (p q : Test) (h : forall i, p i <-> q i) :
    count n p = count n q := by
  rw [show p = q from funext (fun i => propext (h i))]

-- Place A at the left and B at the right. The n-c rows failing C form
-- the gap [l,r). It starts as close to n-b as possible with r <= n.
/-- Construct predicates attaining the lower bound with truncated natural subtraction. -/
theorem sharp (n a b c : Nat) (ha : a <= n) (hb : b <= n) (hc : c <= n) :
    exists A B C : Test, count n A = a /\ count n B = b /\ count n C = c /\
      count n (allThree A B C) = a+b+c-2*n := by
  let l := min c (n-b)
  let r := l+(n-c)
  let A : Test := fun i => 0 <= i /\ i < a
  let B : Test := fun i => n-b <= i /\ i < n
  let C : Test := fun i => i < l \/ r <= i
  refine Exists.intro A (Exists.intro B (Exists.intro C ?_))
  have joint : count n (allThree A B C) = min n a - r := by
    rw [same n _ (fun i => r <= i /\ i < a) ?_, interval]
    intro i
    dsimp only [allThree,A,B,C,r,l]
    omega
  rw [joint]
  unfold A B C
  rw [interval,interval,outside n l r (by unfold r; omega)]
  unfold r l
  omega

/-- The counts alone force a joint hit exactly when their sum exceeds twice the row count. -/
theorem forced (n a b c : Nat) (ha : a <= n) (hb : b <= n) (hc : c <= n) :
    (forall A B C : Test, count n A = a -> count n B = b -> count n C = c ->
      0 < count n (allThree A B C)) <-> 2*n < a+b+c := by
  constructor
  . intro all
    apply Exists.elim (sharp n a b c ha hb hc)
    intro A hA
    apply Exists.elim hA
    intro B hB
    apply Exists.elim hB
    intro C hC
    have pos := all A B C hC.1 hC.2.1 hC.2.2.1
    omega
  . intro sum A B C ea eb ec
    have le := lower n A B C
    omega

end Connections.Joint
