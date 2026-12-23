import Synergetics.BoxLocal
import Synergetics.TwistBase

/-!
# The first correction to the box count

At the first time an omitted diagonal plane can matter, the east-facing
mass bound is exceeded by just two. The only steps retaining this deficit
are the two that decrement the first coordinate and increase one of the
other coordinates, and the step increasing both transverse coordinates.
As soon as the last type has occurred `s` times the crystal has been left.
From then on every step must decrement the first coordinate.

The count in `hit_loss` keeps the coordinate walls throughout.
The starting site must be inside, with both transverse coordinates
positive. The time is s plus the signed difference between the starting and
ending x coordinates. The front bound, which includes twice s, is exceeded
by two. The opposite bound holds.

Nine of the twelve first moves remove at least two units of excess and restore
both bounds. On these branches `gatedHit_eq_box` gives equality of the counts.
The remaining three directions give the ordered recurrence in TwistBase. Along a box
walk using only these directions, the s-th move of type (0,1,1) puts the coordinate
sum at 3*m+2. The walk has then left the crystal. By `count_zero_box`, the recurrence
with no forced steps left counts its possible completions inside the box. The
correction may still vanish.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC

variable {m n s : Nat} {p q d : FCC.Point}

/-- Only the four steps decreasing x contribute if all other summands vanish. -/
private theorem sum_four (f : FCC.Point → Nat)
    (h : ∀ d ∈ moves, 0 ≤ d.1 → f d = 0) :
    (moves.map f).sum =
      f (-1,1,0) + f (-1,0,1) + f (-1,-1,0) + f (-1,0,-1) := by
  -- The other eight moves leave x unchanged or increase it.
  have e₁ := h (1,1,0) (by decide) (by decide)
  have e₂ := h (1,-1,0) (by decide) (by decide)
  have e₃ := h (1,0,1) (by decide) (by decide)
  have e₄ := h (1,0,-1) (by decide) (by decide)
  have e₅ := h (0,1,1) (by decide) (by decide)
  have e₆ := h (0,1,-1) (by decide) (by decide)
  have e₇ := h (0,-1,1) (by decide) (by decide)
  have e₈ := h (0,-1,-1) (by decide) (by decide)
  simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

/-- With as many steps as the axial distance, every step must decrement x. -/
theorem count_zero_box (time : (n:Int) = p.1 - q.1) :
    count (clipped m) q n 0 p = boxHit m q n p := by
  induction n generalizing p with
  | zero =>
    by_cases b : peak p ≤ 2*m <;> simp [count,boxHit,clipped,b]
  | succ n ih =>
    rw [count,boxHit]
    -- Both recurrences check the same coordinate walls.
    by_cases hc : clipped m p
    · rw [if_pos hc,if_pos (show peak p ≤ 2*m from hc)]
      rw [sum_four]
      · rw [ih (p := shift p (-1,1,0)) (by simp only [shift]; omega),
            ih (p := shift p (-1,0,1)) (by simp only [shift]; omega),
            ih (p := shift p (-1,-1,0)) (by simp only [shift]; omega),
            ih (p := shift p (-1,0,-1)) (by simp only [shift]; omega)]
      -- A nondecreasing first coordinate would leave too few steps to cover the axial distance.
      · intro d _ hx
        by_contra ne
        have bound := (boxHit_support ne).2.1
        simp only [shift] at bound
        omega
    · rw [if_neg hc,if_neg (show ¬ peak p ≤ 2*m from hc)]

/-- Add the three branch corrections when the other nine branches agree. -/
private theorem sum_three (f g : FCC.Point → Nat) {a b c : Nat}
    (u : f (-1,1,0) + a = g (-1,1,0))
    (v : f (-1,0,1) + b = g (-1,0,1))
    (w : f (0,1,1) + c = g (0,1,1))
    (h : ∀ d ∈ moves, -d.1 + d.2.1 + d.2.2 ≤ 0 → f d = g d) :
    (moves.map f).sum + (a + b + c) = (moves.map g).sum := by
  -- List the nine directions whose change in minus x plus y plus z is nonpositive.
  have e₁ := h (1,1,0) (by decide) (by decide)
  have e₂ := h (1,-1,0) (by decide) (by decide)
  have e₃ := h (-1,-1,0) (by decide) (by decide)
  have e₄ := h (1,0,1) (by decide) (by decide)
  have e₅ := h (1,0,-1) (by decide) (by decide)
  have e₆ := h (-1,0,-1) (by decide) (by decide)
  have e₇ := h (0,1,-1) (by decide) (by decide)
  have e₈ := h (0,-1,1) (by decide) (by decide)
  have e₉ := h (0,-1,-1) (by decide) (by decide)
  simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

/-- A first move removing at least the two units of excess restores the box count. -/
private theorem loss_none (hy : 0 < p.2.1) (hz : 0 < p.2.2)
    (time : ((n+1:Nat):Int) = p.1 - q.1 + (s+1:Nat))
    (front : p.1 + p.2.1 + p.2.2 + 2*((s+1:Nat):Int) = 3*(m:Int) + 2)
    (back : q.1 + q.2.1.natAbs + q.2.2.natAbs + 2*((n+1:Nat):Int) - 2*p.1 ≤ 3*(m:Int))
    (hd : d ∈ moves) (away : -d.1 + d.2.1 + d.2.2 ≤ 0) :
    gatedHit m q n (shift p d) = boxHit m q n (shift p d) := by
  -- Each coordinate can drop by at most one. Both transverse coordinates therefore stay nonnegative.
  have low : ∀ u ∈ moves, -1 ≤ u.1 ∧ -1 ≤ u.2.1 ∧ -1 ≤ u.2.2 := by decide
  obtain ⟨hx,dy,dz⟩ := low d hd
  -- The front equality gives parity. The direction test and remaining time give the two cap bounds.
  apply gatedHit_eq_box
  · rw [gatedHit_parity _ hd]
    unfold mass
    omega
  · simp only [shift]
    omega
  · simp only [shift]
    omega

/-- With the stated time and diagonal bounds, the directed count gives exactly the box overcount. -/
private theorem loss_guarded (hy : 0 < p.2.1) (hz : 0 < p.2.2)
    (time : (n:Int) = p.1 - q.1 + s)
    (front : p.1 + p.2.1 + p.2.2 + 2*(s:Int) = 3*(m:Int) + 2)
    (back : q.1 + q.2.1.natAbs + q.2.2.natAbs + 2*(n:Int) - 2*p.1 ≤ 3*(m:Int)) :
    gatedHit m q n p + count (clipped m) q n s p = boxHit m q n p := by
  induction n generalizing p s with
  | zero =>
    -- With zero time, a positive forced count prevents an endpoint match.
    cases s with
    | zero =>
      have no : ¬ Inside m p := by unfold Inside mass; omega
      rw [gatedHit,if_neg no,zero_add,count_zero_box (by omega)]
    | succ s =>
      have ne : p ≠ q := by intro e; subst q; omega
      simp [gatedHit,Graph.hit,boxHit,count,ne]
  | succ n ih =>
    cases s with
    | zero =>
      -- With no forced moves left, the front equality already puts the site outside the crystal.
      have no : ¬ Inside m p := by unfold Inside mass; omega
      rw [gatedHit,if_neg no,zero_add,count_zero_box (by omega)]
    | succ s =>
      by_cases hc : clipped m p
      · rw [count,if_pos hc]
        -- Compare all twelve continuations, carrying a correction on three directions only.
        have sub :
            (moves.map fun d => gatedHit m q n (shift p d)).sum +
            (count (clipped m) q n (s+1) (shift p (-1,1,0)) +
             count (clipped m) q n (s+1) (shift p (-1,0,1)) +
             count (clipped m) q n s (shift p (0,1,1))) = boxHit m q (n+1) p := by
          rw [boxHit,if_pos (show peak p ≤ 2*m from hc)]
          apply sum_three
          · exact ih (p := shift p (-1,1,0)) (s := s+1) (by simp only [shift]; omega)
              (by simp only [shift]; omega) (by simp only [shift]; omega)
              (by simp only [shift]; omega) (by simp only [shift]; omega)
          · exact ih (p := shift p (-1,0,1)) (s := s+1) (by simp only [shift]; omega)
              (by simp only [shift]; omega) (by simp only [shift]; omega)
              (by simp only [shift]; omega) (by simp only [shift]; omega)
          -- The transverse move spends one forced step and leaves x unchanged.
          · exact ih (p := shift p (0,1,1)) (s := s) (by simp only [shift]; omega)
              (by simp only [shift]; omega) (by simp only [shift]; omega)
              (by simp only [shift]; omega) (by simp only [shift]; omega)
          · exact fun d hd h => loss_none hy hz time front back hd h
        -- At an inside site the gated recurrence expands over the full move list.
        by_cases hp : Inside m p
        · rw [gatedHit_step hp]
          exact sub
        · have z : boxHit m q (n+1) p = 0 := by
            -- A nonzero box continuation would force this clipped site to meet the remaining crystal
            -- tests.
            by_contra nz
            obtain ⟨pk,_,upper⟩ := boxHit_support nz
            apply hp
            unfold Inside mass
            omega
          rw [gatedHit,if_neg hp]
          omega
      -- Outside the coordinate walls all three counts vanish.
      · have no : ¬ Inside m p := fun h => hc h.1
        rw [count,if_neg hc,gatedHit,if_neg no,boxHit,if_neg (show ¬ peak p ≤ 2*m from hc)]

/-- At first contact with an east diagonal, and before the west
diagonals can intervene, the box overcount is exactly the directed
recurrence `count` with the transverse walls retained. -/
theorem hit_loss (hp : Inside m p) (hy : 0 < p.2.1) (hz : 0 < p.2.2)
    (time : (n:Int) = p.1 - q.1 + s)
    (front : p.1 + p.2.1 + p.2.2 + 2*(s:Int) = 3*(m:Int) + 2)
    (back : q.1 + q.2.1.natAbs + q.2.2.natAbs + 2*(n:Int) - 2*p.1 ≤ 3*(m:Int)) :
    (crystal m).hit q n p + count (clipped m) q n s p = boxHit m q n p := by
  simpa only [gatedHit,if_pos hp] using loss_guarded hy hz time front back

end Synergetics.Vacancy.Twist
