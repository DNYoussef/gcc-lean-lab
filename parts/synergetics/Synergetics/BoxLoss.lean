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
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC

variable {m n s : Nat} {p q d : FCC.Point}

private theorem sum_four (f : FCC.Point → Nat)
    (h : ∀ d ∈ moves, 0 ≤ d.1 → f d = 0) :
    (moves.map f).sum =
      f (-1,1,0) + f (-1,0,1) + f (-1,-1,0) + f (-1,0,-1) := by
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
    by_cases hc : clipped m p
    · rw [if_pos hc,if_pos (show peak p ≤ 2*m from hc)]
      rw [sum_four]
      · rw [ih (p := shift p (-1,1,0)) (by simp only [shift]; omega),
            ih (p := shift p (-1,0,1)) (by simp only [shift]; omega),
            ih (p := shift p (-1,-1,0)) (by simp only [shift]; omega),
            ih (p := shift p (-1,0,-1)) (by simp only [shift]; omega)]
      · intro d _ hx
        by_contra ne
        have bound := (boxHit_support ne).2.1
        simp only [shift] at bound
        omega
    · rw [if_neg hc,if_neg (show ¬ peak p ≤ 2*m from hc)]

private theorem sum_three (f g : FCC.Point → Nat) {a b c : Nat}
    (u : f (-1,1,0) + a = g (-1,1,0))
    (v : f (-1,0,1) + b = g (-1,0,1))
    (w : f (0,1,1) + c = g (0,1,1))
    (h : ∀ d ∈ moves, -d.1 + d.2.1 + d.2.2 ≤ 0 → f d = g d) :
    (moves.map f).sum + (a + b + c) = (moves.map g).sum := by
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

private theorem loss_none (hy : 0 < p.2.1) (hz : 0 < p.2.2)
    (time : ((n+1:Nat):Int) = p.1 - q.1 + (s+1:Nat))
    (front : p.1 + p.2.1 + p.2.2 + 2*((s+1:Nat):Int) = 3*(m:Int) + 2)
    (back : q.1 + q.2.1.natAbs + q.2.2.natAbs + 2*((n+1:Nat):Int) - 2*p.1 ≤ 3*(m:Int))
    (hd : d ∈ moves) (away : -d.1 + d.2.1 + d.2.2 ≤ 0) :
    gatedHit m q n (shift p d) = boxHit m q n (shift p d) := by
  have low : ∀ u ∈ moves, -1 ≤ u.1 ∧ -1 ≤ u.2.1 ∧ -1 ≤ u.2.2 := by decide
  obtain ⟨hx,dy,dz⟩ := low d hd
  apply gatedHit_eq_box
  · rw [gatedHit_parity _ hd]
    unfold mass
    omega
  · simp only [shift]
    omega
  · simp only [shift]
    omega

private theorem loss_guarded (hy : 0 < p.2.1) (hz : 0 < p.2.2)
    (time : (n:Int) = p.1 - q.1 + s)
    (front : p.1 + p.2.1 + p.2.2 + 2*(s:Int) = 3*(m:Int) + 2)
    (back : q.1 + q.2.1.natAbs + q.2.2.natAbs + 2*(n:Int) - 2*p.1 ≤ 3*(m:Int)) :
    gatedHit m q n p + count (clipped m) q n s p = boxHit m q n p := by
  induction n generalizing p s with
  | zero =>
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
      have no : ¬ Inside m p := by unfold Inside mass; omega
      rw [gatedHit,if_neg no,zero_add,count_zero_box (by omega)]
    | succ s =>
      by_cases hc : clipped m p
      · rw [count,if_pos hc]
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
          · exact ih (p := shift p (0,1,1)) (s := s) (by simp only [shift]; omega)
              (by simp only [shift]; omega) (by simp only [shift]; omega)
              (by simp only [shift]; omega) (by simp only [shift]; omega)
          · exact fun d hd h => loss_none hy hz time front back hd h
        by_cases hp : Inside m p
        · rw [gatedHit_step hp]
          exact sub
        · have z : boxHit m q (n+1) p = 0 := by
            by_contra nz
            obtain ⟨pk,_,upper⟩ := boxHit_support nz
            apply hp
            unfold Inside mass
            omega
          rw [gatedHit,if_neg hp]
          omega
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
