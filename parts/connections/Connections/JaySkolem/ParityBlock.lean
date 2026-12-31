import Connections.JaySkolem.SkolemParity

/-! Textbook Vandermonde elimination for one parity of a symmetric matrix. -/
namespace Connections.JaySkolem
open Finset Matrix
variable {I : Type*}

private theorem eliminate (s : Finset I) (r : I -> Real) (b : Nat)
    (w : I -> Real) (hw : forall i, r i = 0 -> w i = 0)
    (block : forall t, t < s.card ->
      s.sum (fun i => w i * r i ^ (b+t)) = 0) :
    forall j : Nat, s.sum (fun i => w i * r i ^ j) = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at block
    by_cases z : r i = 0
    . simp only [sum_insert hi, hw i z, zero_mul, zero_add] at block
      simp only [sum_insert hi, hw i z, zero_mul, zero_add]
      exact ih w hw (fun t ht => block t (by omega))
    let f (j : Nat) := (insert i s : Finset I).sum (fun k => w k * r k ^ j)
    let d (k : I) := w k * (r k - r i)
    have step (j : Nat) :
        s.sum (fun k => d k * r k ^ j) = f (j+1) - r i * f j := by
      simp only [f, sum_insert hi, mul_add, mul_sum, add_sub_add_comm,
        <- sum_sub_distrib]
      rw [show w i * r i ^ (j+1) - r i * (w i * r i ^ j) = 0 by ring, zero_add]
      apply sum_congr rfl
      intro k _
      unfold d
      ring
    have vanish : forall j : Nat, s.sum (fun k => d k * r k ^ j) = 0 := by
      apply ih d
      . intro k hk
        simp [d, hw k hk]
      . intro t ht
        rw [step, Nat.add_assoc]
        unfold f
        rw [block (t+1) (by omega), block t (by omega), mul_zero, sub_zero]
    have geom (j : Nat) : f j = r i ^ j * f 0 := by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [sub_eq_zero.mp ((step j).symm.trans (vanish j)), hj]
        ring
    have start : f b = 0 := block 0 (by omega)
    rw [geom] at start
    intro j
    change f j = 0
    rw [geom, (mul_eq_zero.mp start).resolve_left (pow_ne_zero b z), mul_zero]

variable [Fintype I] [DecidableEq I]

/-- Any fixed block starting at b+1 tests eventual vanishing. -/
theorem parity_block (A : Matrix I I Real) (ha : A.IsSymm) (u v : I -> Real)
    (e b : Nat) :
    (exists N : Nat, forall j, N <= j ->
      dotProduct u (mulVec (A ^ (2*j+e)) v) = 0) <->
    (forall t, t < Fintype.card I ->
      dotProduct u (mulVec (A ^ (2*(b+1+t)+e)) v) = 0) := by
  cases symm_powSum A ha u v with
  | intro c h =>
    cases h with
    | intro l h =>
      let f (j : Nat) := dotProduct u (mulVec (A ^ (2*(j+1)+e)) v)
      let w (i : I) := c i * l i ^ (2+e)
      let r (i : I) := l i ^ 2
      have rep (j : Nat) : f j = univ.sum (fun i => w i * r i ^ j) := by
        unfold f
        rw [h]
        apply sum_congr rfl
        intro i _
        rw [show 2*(j+1)+e = (2+e)+2*j by omega, pow_add, pow_mul, <- mul_assoc]
      have extend (m : Nat) (test : forall t, t < Fintype.card I -> f (m+t) = 0) :
          forall j, f j = 0 := by
        simp only [rep] at test
        simp only [rep]
        apply eliminate univ r m w
        . intro i hi
          simp [w, show l i = 0 from sq_eq_zero_iff.mp hi, zero_pow (by omega : Ne (2+e) 0)]
        . simpa only [card_univ] using test
      constructor
      . intro tail t _
        cases tail with
        | intro N hn =>
          rw [show b+1+t = b+t+1 by omega]
          exact extend N (fun k _ => hn (N+k+1) (by omega)) (b+t)
      . intro test
        refine Exists.intro 1 ?_
        intro j hj
        have ht (t : Nat) (ht : t < Fintype.card I) : f (b+t) = 0 := by
          unfold f
          rw [show b+t+1 = b+1+t by omega]
          exact test t ht
        cases j with
        | zero => omega
        | succ k => exact extend b ht k

/-- The zero matrix on one coordinate leaves the zeroth even sample equal to one. -/
theorem zero_exception :
    let A : Matrix (Fin 1) (Fin 1) Real := 0
    let u : Fin 1 -> Real := fun _ => 1
    A.IsSymm /\ dotProduct u (mulVec (A ^ (0 : Nat)) u) = 1 /\
      forall j : Nat, 0 < j -> dotProduct u (mulVec (A ^ (2*j)) u) = 0 := by
  dsimp
  refine And.intro (by simp [Matrix.IsSymm]) (And.intro ?_ ?_)
  . simp [dotProduct]
  . intro j hj
    rw [zero_pow (by omega : Ne (2*j) 0)]
    simp

end Connections.JaySkolem
