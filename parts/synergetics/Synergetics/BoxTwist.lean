import Synergetics.BoxBase

/-!
# Quarter-turn symmetry of the endpoint kernel in the coordinate box

Each FCC step advances two coordinate walks. Fix the schedule. Now choose the three
line walks independently, each subject to its own walls and endpoints. Reversal swaps
endpoints and reflection swaps the ends of the interval without changing the count.

For example, choosing xy and then yz gives one advance on x, two on y
and one on z. Every choice of three legal line walks of those lengths
fills the schedule in exactly one way. In `box_twist` the two transverse
walks exchange lengths, and endpoint reversal and sign change identify
the resulting factors. This works in the coordinate box at every time.
An additional diagonal face would couple the coordinates again.

In [GerminaEtAl2010], pp. 9-10, Theorem 3.1, take three path graphs with
all signs positive and allow exactly two coordinates to move. Expanding
a power of their product graph's adjacency matrix gives the schedule
sum in `expand`. The quarter-turn identity also uses the equal intervals.

References
[GerminaEtAl2010] K. A. Germina, Shahul Hameed K and Thomas Zaslavsky.
On Products and Line Graphs of Signed Graphs, their Eigenvalues and Energy.
Preprint, version 1, 2010. arxiv:1010.3884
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

/-- A start beyond either wall gives zero even at time zero. -/
theorem line_out {m : Nat} {x : Int} (h : ¬ x.natAbs ≤ 2*m) (t : Nat) (y : Int) :
    line m t x y = 0 := by
  cases t <;> simp [line,h]

/-- Split at the final step, so the endpoint now carries the wall test. -/
private theorem last_step (m t : Nat) (x y : Int) :
    line m (t+1) x y = if y.natAbs ≤ 2*m then
      line m t x (y+1) + line m t x (y+ -1) else 0 := by
  induction t generalizing x with
  | zero =>
    -- One step between allowed endpoints works in both directions.
    simp only [line]
    split_ifs <;> omega
  | succ t ih =>
    -- Separate first and last moves. A failure at either endpoint kills all four terms.
    rw [line,ih (x+1),ih (x+ -1),line,line]
    split_ifs <;> omega

/-- Reversing a path interchanges its endpoints and preserves the interval constraint. -/
theorem line_symm (m t : Nat) (x y : Int) : line m t x y = line m t y x := by
  induction t generalizing x y with
  | zero =>
    simp only [line]
    split_ifs <;> omega
  | succ t ih =>
    -- Match the last move of one path with the first move of its reverse.
    rw [last_step, line, ih x (y+1), ih x (y+ -1)]

/-- Reflection of the entire interval swaps left and right at each step. -/
theorem line_neg (m t : Nat) (x y : Int) : line m t (-x) (-y) = line m t x y := by
  induction t generalizing x with
  | zero => simp [line]
  | succ t ih =>
    -- Negate both neighbors and interchange their two contributions.
    rw [line,line,Int.natAbs_neg,show -x+1 = -(x+ -1) by omega,
      show -x+ -1 = -(x+1) by omega,ih,ih,Nat.add_comm]

/-- Sum a function of the three numbers of advances over all schedules
of `t` choices from the coordinate pairs xy, xz, yz. -/
def sched : Nat → (Nat → Nat → Nat → Nat) → Nat
  | 0, f => f 0 0 0
  | t+1, f => sched t fun i j k =>
      f (i+1) (j+1) k + f (i+1) j (k+1) + f i (j+1) (k+1)

/-- Every schedule contributes zero if the function vanishes everywhere. -/
theorem sched_zero (t : Nat) : sched t (fun _ _ _ => 0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [sched,Nat.add_zero] using ih

/-- A sum over schedules distributes over two possible contributions for each schedule. -/
theorem sched_add (t : Nat) (f g : Nat → Nat → Nat → Nat) :
    sched t f + sched t g = sched t (fun i j k => f i j k + g i j k) := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    -- Combine the shorter sums, then regroup the six terms by the next coordinate pair.
    rw [sched,sched,sched,ih]
    apply congrArg (sched t)
    funext i j k
    omega

/-- Exchanging the last two axes permutes schedules and preserves the sum. -/
theorem sched_swap (t : Nat) (f : Nat → Nat → Nat → Nat) :
    sched t f = sched t (fun i j k => f i k j) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    -- The exchange swaps the xy and xz branches and leaves the yz branch unchanged.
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
    -- At length zero the box and endpoint tests split into three independent tests.
    simp only [boxHit,sched,line,peak,Prod.mk.injEq,max_le_iff]
    split_ifs <;> omega
  | succ t ih =>
    rw [boxHit]
    simp only [peak,max_le_iff]
    -- Outside the box a line factor vanishes, regardless of the schedule.
    by_cases hx : x.natAbs ≤ 2*m
    · by_cases hy : y.natAbs ≤ 2*m
      · by_cases hz : z.natAbs ≤ 2*m
        -- Inside, group the twelve moves as three choices of pair and four choices of signs.
        · rw [if_pos ⟨hx,hy,hz⟩,sched]
          simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            Nat.add_zero,shift,Int.add_zero,ih,sched_add]
          apply congrArg (sched t)
          funext i j k
          -- Multiplying the two moving line recurrences recovers the four sign choices for each pair.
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
  -- Swap the transverse lengths for one endpoint, leaving the longitudinal count untouched.
  rw [expand,expand,sched_swap]
  apply congrArg (sched t)
  funext i j k
  -- Reverse the two line walks as needed. Reflect both ends of one to move the minus sign.
  rw [line_symm m j b a,line_symm m k a (-b),
    show line m k (-b) a = line m k b (-a) by simpa using line_neg m k b (-a)]
  ac_rfl

end Synergetics.Vacancy
