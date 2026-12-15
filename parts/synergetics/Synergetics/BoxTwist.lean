import Synergetics.BoxBase

/-!
# Quarter-turn symmetry of the endpoint kernel in the coordinate box

Each FCC step advances exactly two coordinate walks. Once their schedule
is fixed, signs of the individual advances are independent. Reversing
or reflecting one of those one-dimensional walks preserves its count.
-/

set_option autoImplicit false
namespace Synergetics.Vacancy

open Synergetics.FCC

namespace BoxCount

/-- A one-dimensional walk killed on leaving the integer interval
`[-2m,2m]`. Both endpoints and all intermediate points must lie in it. -/
def line (m : Nat) : Nat → Int → Int → Nat
  | 0, x, y => if x = y ∧ x.natAbs ≤ 2*m then 1 else 0
  | t+1, x, y => if x.natAbs ≤ 2*m then
      line m t (x+1) y + line m t (x+ -1) y else 0

theorem line_out {m : Nat} {x : Int} (h : ¬ x.natAbs ≤ 2*m) (t : Nat) (y : Int) :
    line m t x y = 0 := by
  cases t <;> simp [line,h]

private theorem last_step (m t : Nat) (x y : Int) :
    line m (t+1) x y = if y.natAbs ≤ 2*m then
      line m t x (y+1) + line m t x (y+ -1) else 0 := by
  induction t generalizing x with
  | zero =>
    simp only [line]
    split_ifs <;> omega
  | succ t ih =>
    rw [line,ih (x+1),ih (x+ -1),line,line]
    split_ifs <;> omega

theorem line_symm (m t : Nat) (x y : Int) : line m t x y = line m t y x := by
  induction t generalizing x y with
  | zero =>
    simp only [line]
    split_ifs <;> omega
  | succ t ih =>
    rw [last_step, line, ih x (y+1), ih x (y+ -1)]

theorem line_neg (m t : Nat) (x y : Int) : line m t (-x) (-y) = line m t x y := by
  induction t generalizing x with
  | zero => simp [line]
  | succ t ih =>
    rw [line,line,Int.natAbs_neg,show -x+1 = -(x+ -1) by omega,
      show -x+ -1 = -(x+1) by omega,ih,ih,Nat.add_comm]

/-- Sum a function of the three numbers of advances over all schedules
of `t` choices from the coordinate pairs xy, xz, yz. -/
def sched : Nat → (Nat → Nat → Nat → Nat) → Nat
  | 0, f => f 0 0 0
  | t+1, f => sched t fun i j k =>
      f (i+1) (j+1) k + f (i+1) j (k+1) + f i (j+1) (k+1)

theorem sched_zero (t : Nat) : sched t (fun _ _ _ => 0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [sched,Nat.add_zero] using ih

theorem sched_add (t : Nat) (f g : Nat → Nat → Nat → Nat) :
    sched t f + sched t g = sched t (fun i j k => f i j k + g i j k) := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [sched,sched,sched,ih]
    apply congrArg (sched t)
    funext i j k
    omega

theorem sched_swap (t : Nat) (f : Nat → Nat → Nat → Nat) :
    sched t f = sched t (fun i j k => f i k j) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [sched,sched,ih]
    apply congrArg (sched t)
    funext i j k
    omega

/-- Separation into three independent one-dimensional counts. -/
theorem expand (m t : Nat) (x y z u v w : Int) :
    boxHit m (u,v,w) t (x,y,z) =
    sched t fun i j k => line m i x u * line m j y v * line m k z w := by
  induction t generalizing x y z with
  | zero =>
    simp only [boxHit,sched,line,peak,Prod.mk.injEq,max_le_iff]
    split_ifs <;> omega
  | succ t ih =>
    rw [boxHit]
    simp only [peak,max_le_iff]
    by_cases hx : x.natAbs ≤ 2*m
    · by_cases hy : y.natAbs ≤ 2*m
      · by_cases hz : z.natAbs ≤ 2*m
        · rw [if_pos ⟨hx,hy,hz⟩,sched]
          simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            Nat.add_zero,shift,Int.add_zero,ih,sched_add]
          apply congrArg (sched t)
          funext i j k
          simp only [line,if_pos hx,if_pos hy,if_pos hz,Nat.mul_add,Nat.add_mul]
          ac_rfl
        · simp only [hz,and_false,if_false,line_out hz,Nat.mul_zero,sched_zero]
      · simp only [hy,false_and,and_false,if_false,line_out hy,Nat.mul_zero,
          Nat.zero_mul,sched_zero]
    · simp only [hx,false_and,if_false,line_out hx,Nat.zero_mul,sched_zero]

end BoxCount

open BoxCount

/-- Opposite quarter-turns of the final transverse coordinates give
equal walk counts for every length in the coordinate box. -/
theorem box_twist (m t : Nat) (x y a b : Int) :
    boxHit m (y,-b,a) t (x,a,b) = boxHit m (y,b,-a) t (x,a,b) := by
  rw [expand,expand,sched_swap]
  apply congrArg (sched t)
  funext i j k
  rw [line_symm m j b a,line_symm m k a (-b),
    show line m k (-b) a = line m k b (-a) by simpa using line_neg m k b (-a)]
  ac_rfl

end Synergetics.Vacancy
