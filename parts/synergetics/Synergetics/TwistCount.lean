import Mathlib.Data.Nat.Choose.Basic
import Synergetics.TwistSites

/-!
# Transverse counts at the first possible crossing of an octahedral face

Use `u = y+z` and `v = y-z`. A step decreasing the first coordinate
changes both u and v by one, with independent choices of signs.
A forced step of type (0,1,1) adds two to u while leaving v fixed.
-/

set_option autoImplicit false
namespace Synergetics.Vacancy.Twist

/-- Binomial coefficient indexed by twice its lower argument. Negative
and odd indices count no walks. -/
def bin (n : Nat) (i : Int) : Nat :=
  if 0 ≤ i ∧ i % 2 = 0 then Nat.choose n (i.toNat/2) else 0

theorem bin_twice (n k : Nat) : bin n (2*k) = n.choose k := by
  rw [bin,if_pos (by omega),show (2*(k:Int)).toNat/2 = k by omega]

theorem bin_start (i : Int) : bin 0 i = if i = 0 then 1 else 0 := by
  by_cases h : i = 0
  · subst i; rfl
  rw [if_neg h,bin]
  split
  · apply Nat.choose_eq_zero_of_lt
    omega
  · rfl

theorem bin_nonpos (n : Nat) {i : Int} (h : i ≤ 0) :
    bin n i = if i = 0 then 1 else 0 := by
  by_cases z : i = 0
  · subst i; simp [bin]
  · rw [if_neg z,bin,if_neg (by omega)]

theorem bin_step (n : Nat) (i : Int) :
    bin (n+1) i = bin n (i-2) + bin n i := by
  by_cases h : i ≤ 0
  · rw [bin_nonpos _ h,bin_nonpos _ h,bin_nonpos _ (i := i-2) (by omega),
      if_neg (by omega : i-2 ≠ 0),zero_add]
  by_cases even : i%2 = 0
  · rw [bin,bin,bin,if_pos (by omega),if_pos (by omega),if_pos (by omega),
      Nat.choose_succ_left _ _ (by omega),show (i-2).toNat/2 = i.toNat/2-1 by omega]
  · rw [bin,bin,bin,if_neg (by omega),if_neg (by omega),if_neg (by omega),zero_add]

open Synergetics.FCC

/-- Twice the required number of positive changes of y+z among the
ordinary steps. Forced steps each add two to y+z. -/
def uIndex (q : FCC.Point) (n s : Nat) (p : FCC.Point) : Int :=
  q.2.1 + q.2.2 - (p.2.1+p.2.2) + n - 3*(s:Int)

/-- Twice the required number of positive changes of y-z. -/
def vIndex (q : FCC.Point) (n s : Nat) (p : FCC.Point) : Int :=
  q.2.1 - q.2.2 - (p.2.1-p.2.2) + n - (s:Int)

theorem too_many {n s : Nat} (h : n < s) (P : FCC.Point → Prop) (q p : FCC.Point) :
    count P q n s p = 0 := by
  induction n generalizing s p with
  | zero => simp [count,show s ≠ 0 by omega]
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [count,ih (s := s+1) (by omega),ih (s := s+1) (by omega),
        ih (s := s) (by omega)]
      simp

/-- After the last forced step the two signs are independent. -/
theorem free_zero (n : Nat) (q p : FCC.Point) (hx : p.1 = q.1 + (n:Int)) :
    count free q n 0 p = bin n (uIndex q n 0 p) * bin n (vIndex q n 0 p) := by
  induction n generalizing p with
  | zero =>
    simp only [count,free,true_and,and_true,bin_start]
    unfold uIndex vIndex
    simp only [Prod.ext_iff]
    split_ifs <;> omega
  | succ n ih =>
    rw [count,if_pos (show free p from trivial),
      ih _ (by simp only [shift]; omega),ih _ (by simp only [shift]; omega),
      ih _ (by simp only [shift]; omega),ih _ (by simp only [shift]; omega),
      bin_step,bin_step]
    let u := uIndex q (n+1) 0 p
    let v := vIndex q (n+1) 0 p
    rw [show uIndex q n 0 (shift p (-1,1,0)) = u-2 by simp only [u,uIndex,shift]; omega,
        show uIndex q n 0 (shift p (-1,0,1)) = u-2 by simp only [u,uIndex,shift]; omega,
        show uIndex q n 0 (shift p (-1,-1,0)) = u by simp only [u,uIndex,shift]; omega,
        show uIndex q n 0 (shift p (-1,0,-1)) = u by simp only [u,uIndex,shift]; omega,
        show vIndex q n 0 (shift p (-1,1,0)) = v-2 by simp only [v,vIndex,shift]; omega,
        show vIndex q n 0 (shift p (-1,0,1)) = v by simp only [v,vIndex,shift]; omega,
        show vIndex q n 0 (shift p (-1,-1,0)) = v by simp only [v,vIndex,shift]; omega,
        show vIndex q n 0 (shift p (-1,0,-1)) = v-2 by simp only [v,vIndex,shift]; omega]
    simp only [Nat.add_mul,Nat.mul_add]
    unfold u v
    ac_rfl

/-- The first sign word has length n. Its first s minus signs represent
the forced steps and the remaining signs record ordinary changes of y+z.
The second word records the n-s ordinary changes of y-z. The bound on
the first index ensures that the first word has at least s minus signs. -/
theorem count_free {n s : Nat} {q p : FCC.Point} (hs : s ≤ n)
    (hx : p.1 = q.1 + (n:Int) - (s:Int)) (hu : uIndex q n s p ≤ 2*((n:Int)-s)) :
    count free q n s p = bin n (uIndex q n s p) * bin (n-s) (vIndex q n s p) := by
  induction n generalizing s p with
  | zero =>
    obtain rfl : s = 0 := by omega
    exact free_zero 0 q p (by omega)
  | succ n ih =>
    cases s with
    | zero => exact free_zero (n+1) q p (by omega)
    | succ s =>
      let u := uIndex q (n+1) (s+1) p
      let v := vIndex q (n+1) (s+1) p
      have us : uIndex q n s (shift p (0,1,1)) = u := by simp only [u,uIndex,shift]; omega
      have vs : vIndex q n s (shift p (0,1,1)) = v := by simp only [v,vIndex,shift]; omega
      rw [count,if_pos (show free p from trivial),
        ih (s := s) (by omega) (by simp only [shift]; omega) (by rw [us]; unfold u; omega),
        us,vs,Nat.succ_sub_succ_eq_sub]
      by_cases he : s = n
      · subst s
        rw [too_many (by omega : n < n+1),too_many (by omega : n < n+1),zero_add,zero_add,
          bin_nonpos n (i := u) (by unfold u; omega),bin_nonpos (n+1) (by omega)]
      have u₁ : uIndex q n (s+1) (shift p (-1,1,0)) = u-2 :=
        by simp only [u,uIndex,shift]; omega
      have u₂ : uIndex q n (s+1) (shift p (-1,0,1)) = u-2 :=
        by simp only [u,uIndex,shift]; omega
      have v₁ : vIndex q n (s+1) (shift p (-1,1,0)) = v-2 :=
        by simp only [v,vIndex,shift]; omega
      have v₂ : vIndex q n (s+1) (shift p (-1,0,1)) = v :=
        by simp only [v,vIndex,shift]; omega
      rw [ih (s := s+1) (by omega) (by simp only [shift]; omega) (by rw [u₁]; unfold u; omega),
        ih (s := s+1) (by omega) (by simp only [shift]; omega) (by rw [u₂]; unfold u; omega),
        u₁,u₂,v₁,v₂,bin_step n,show n-s = n-(s+1)+1 by omega,
        bin_step (n-(s+1)),← Nat.mul_add,Nat.add_mul]

/-- Unrestricted crossing count for the positive quarter-turn. -/
theorem count_target (m a s : Nat) (hm : 7 ≤ m) (_ha : a = 2 ∨ a = 3) (hs : 2*s+a=m+1) :
    count free (target m a) (4*m-2+s) s (start m a) =
    Nat.choose (4*m-2+s) (2*m-1-s-1) * Nat.choose (4*m-2) (2*m-1-a) := by
  have u : uIndex (target m a) (4*m-2+s) s (start m a) = 2*((2*m-1-s-1:Nat):Int) := by
    simp only [uIndex,start,target]; omega
  have v : vIndex (target m a) (4*m-2+s) s (start m a) = 2*((2*m-1-a:Nat):Int) := by
    simp only [vIndex,start,target]; omega
  rw [count_free (by omega) (by simp only [start,target]; omega) (by rw [u]; omega),
    u,v,Nat.add_sub_cancel,bin_twice,bin_twice]

/-- Unrestricted crossing count for the negative quarter-turn. The
second word is counted by the number of negative changes of y-z. -/
theorem count_other (m a s : Nat) (hm : 7 ≤ m) (_ha : a = 2 ∨ a = 3) (hs : 2*s+a=m+1) :
    count free (other m a) (4*m-2+s) s (start m a) =
    Nat.choose (4*m-2+s) (2*m-1-s-a) * Nat.choose (4*m-2) (2*m-1-1) := by
  have u : uIndex (other m a) (4*m-2+s) s (start m a) = 2*((2*m-1-s-a:Nat):Int) := by
    simp only [uIndex,start,other]; omega
  have v : vIndex (other m a) (4*m-2+s) s (start m a) = 2*((2*m:Nat):Int) := by
    simp only [vIndex,start,other]; omega
  rw [count_free (by omega) (by simp only [start,other]; omega) (by rw [u]; omega),
    u,v,Nat.add_sub_cancel,bin_twice,bin_twice]
  exact congrArg _ (Nat.choose_symm_of_eq_add (by omega : 4*m-2 = 2*m+(2*m-1-1)))

end Synergetics.Vacancy.Twist
