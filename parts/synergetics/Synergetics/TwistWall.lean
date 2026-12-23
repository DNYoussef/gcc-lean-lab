import Mathlib.Data.Nat.Choose.Basic
import Synergetics.TwistSites

/-!
# A binomial upper bound for walks rejected by the upper y wall

If the remaining time is no greater than the cost of a detour via the
wall, a walk that incurs a loss must saturate that detour inequality.
On its way to the wall the only possible steps are y-positive, z-negative
and the designated transverse-only steps. After the wall all ordinary
steps must decrease the transverse sum. The binomial counts mark the
z-negative and designated steps. The proof compares recurrences directly.

In a simple symmetric walk one can reflect the path after it hits
a wall and count paths to the reflected endpoint [AvenaEtAl2016],
p. 7, Lemma 1.11. Here reflection could violate the order imposed
on the forced moves.

Instead `guard_bound` compares the remaining time with the cost of
visiting the first forbidden level and reaching the target. If time
falls short, no path is lost. At equality, the surviving choices
in the error estimate obey Pascal's recurrence. For the endpoints
of `wall_bound` the cost exceeds the time by two steps when a is
two and equals it when a is three. This controls the upper y wall
alone. Other faces require their own checks.

References
[AvenaEtAl2016] Luca Avena, Markus Heydenreich, Frank den Hollander, Evgeny Verbitskiy and
Willem van Zuijlen.
Random Walks.
Leiden University lecture notes, 2016.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC

/-- A Pascal coefficient with an integer lower index and a time constraint. -/
private def tickets (n : Nat) (t k : Int) : Nat :=
  if (n:Int) = t ∧ 0 ≤ k then Nat.choose n k.toNat else 0

/-- A ticket requiring more steps than remain contributes zero. -/
private theorem late (n : Nat) (t k : Int) (h : (n:Int) < t) : tickets n t k = 0 := by
  rw [tickets, if_neg (by omega)]

/-- Split the tickets according to whether the first step carries a mark. -/
private theorem advance (n : Nat) (t k : Int) :
    tickets (n+1) t k = tickets n (t-1) (k-1) + tickets n (t-1) k := by
  -- The new step preserves the time test after both time arguments drop by one.
  by_cases ht : ((n+1:Nat):Int) = t
  -- Separate the negative and zero indices before applying Pascal to a positive index.
  · rcases lt_trichotomy k 0 with neg|zero|pos
    · simp only [tickets,if_neg (by omega : ¬ ((n:Int) = t-1 ∧ 0 ≤ k-1)),
        if_neg (by omega : ¬ (((n+1:Nat):Int) = t ∧ 0 ≤ k)),
        if_neg (by omega : ¬ ((n:Int) = t-1 ∧ 0 ≤ k)),add_zero]
    · subst k
      rw [tickets, tickets, tickets, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      simp
    · rw [tickets,tickets,tickets,if_pos (by omega),if_pos (by omega),if_pos (by omega)]
      rw [Nat.choose_succ_left _ _ (by omega),show (k-1).toNat=k.toNat-1 by omega]
  · rw [tickets,tickets,tickets,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

/-- Signed lower bound on remaining time from the transverse sum and the forced moves. -/
private def finish (q : FCC.Point) (s : Nat) (p : FCC.Point) : Int :=
  p.2.1-q.2.1 + (p.2.2-q.2.2) + 3*(s:Int)

/-- Time threshold for a detour through the first forbidden y level, including forced moves. -/
private def via (m : Nat) (q : FCC.Point) (s : Nat) (p : FCC.Point) : Int :=
  4*(m:Int) + 2 - p.2.1 - q.2.1 + (p.2.2-q.2.2) + (s:Int)

/-- On a walk attaining the bound, count negative z steps and forced steps together. -/
private def marks (q : FCC.Point) (s : Nat) (p : FCC.Point) : Int :=
  p.2.2-q.2.2 + 2*(s:Int)

/-- At or below the finish threshold a binomial count bounds the remaining free walks. -/
private theorem end_bound (q : FCC.Point) (n s : Nat) (p : FCC.Point)
    (h : (n:Int) ≤ finish q s p) :
    count free q n s p ≤ tickets n (finish q s p) (marks q s p) := by
  -- Induct on the steps left, keeping the current position and forced count variable.
  induction n generalizing p s with
  | zero =>
    rw [count]
    split
    · rename_i e
      obtain ⟨_,rfl,rfl⟩ := e
      simp [finish,marks,tickets]
    · exact Nat.zero_le _
  | succ n ih =>
    rw [advance]
    cases s with
    | zero =>
      rw [count, if_pos (by trivial)]
      -- Increasing the transverse sum would leave too little time to finish.
      have up : ∀ v : FCC.Point, (n:Int) < finish q 0 v → count free q n 0 v = 0 := by
        intro v hv
        have t := ih 0 v hv.le
        rw [late _ _ _ hv] at t
        omega
      rw [up _ (by unfold finish at *; simp only [shift]; omega),
        up _ (by unfold finish at *; simp only [shift]; omega)]
      -- Either downward step uses one unit of time. Only the z step consumes a mark.
      have y := ih 0 (shift p (-1,-1,0)) (by unfold finish at *; simp only [shift]; omega)
      have z := ih 0 (shift p (-1,0,-1)) (by unfold finish at *; simp only [shift]; omega)
      rw [show finish q 0 (shift p (-1,-1,0)) = finish q 0 p - 1 by
        simp only [finish,shift]; omega] at y
      rw [show finish q 0 (shift p (-1,0,-1)) = finish q 0 p - 1 by
          simp only [finish,shift]; omega,
        show marks q 0 (shift p (-1,0,-1)) = marks q 0 p - 1 by
          simp only [marks,shift]; omega] at z
      rw [show marks q 0 (shift p (-1,-1,0)) = marks q 0 p by simp [marks,shift]] at y
      omega
    | succ s =>
      rw [count, if_pos (by trivial)]
      -- With forced steps pending, neither ordinary increase can meet the time limit.
      have up : ∀ v : FCC.Point, (n:Int) < finish q (s+1) v → count free q n (s+1) v = 0 := by
        intro v hv
        have t := ih (s+1) v hv.le
        rw [late _ _ _ hv] at t
        omega
      rw [up _ (by unfold finish at *; simp only [shift]; omega),
        up _ (by unfold finish at *; simp only [shift]; omega)]
      -- A forced step spends one mark and lowers the finish threshold by one.
      have yz := ih s (shift p (0,1,1)) (by unfold finish at *; simp only [shift]; omega)
      rw [show finish q s (shift p (0,1,1)) = finish q (s+1) p - 1 by
          simp only [finish,shift]; omega,
        show marks q s (shift p (0,1,1)) = marks q (s+1) p - 1 by
          simp only [marks,shift]; omega] at yz
      omega

/-- Allow the boundary y equal to twice the scale and reject all higher sites. -/
private def guardY (m : Nat) (p : FCC.Point) : Prop := p.2.1 ≤ 2*(m:Int)

/-- Outside the allowed half-space the finish estimate already bounds the full count. -/
private theorem guard_reject (m : Nat) (q : FCC.Point) (n s : Nat) (p : FCC.Point)
    (h : (n:Int) ≤ via m q s p) (no : ¬ guardY m p) :
    count free q n s p ≤ count (guardY m) q n s p +
      tickets n (via m q s p) (marks q s p) := by
  -- At a forbidden site the detour threshold is at most the finish threshold.
  have e : via m q s p ≤ finish q s p := by
    unfold guardY at no
    unfold via finish
    omega
  have f := end_bound q n s p (h.trans e)
  -- Equality transfers the bound directly. A strict inequality leaves no time to finish.
  rcases e.eq_or_lt with a|b
  · rw [a]
    omega
  · rw [late _ _ _ (h.trans_lt b)] at f
    omega

/-- Bound the excess of free walks over those staying under the wall by the ticket count. -/
private theorem guard_bound (m : Nat) (q : FCC.Point) (n s : Nat) (p : FCC.Point)
    (h : (n:Int) ≤ via m q s p) :
    count free q n s p ≤ count (guardY m) q n s p +
      tickets n (via m q s p) (marks q s p) := by
  -- Compare the two recurrences at the current site before considering any next move.
  induction n generalizing p s with
  | zero =>
    by_cases ok : guardY m p
    · rw [count,count]
      simp only [free,ok,true_and]
      omega
    · exact guard_reject m q 0 s p h ok
  | succ n ih =>
    by_cases ok : guardY m p
    · rw [advance]
      -- A strict time deficit removes the error term for that branch.
      have noLoss : ∀ v : FCC.Point, (n:Int) < via m q s v →
          count free q n s v ≤ count (guardY m) q n s v := by
        intro v hv
        have t := ih s v hv.le
        rw [late _ _ _ hv] at t
        omega
      -- Increasing y moves one step toward the wall without spending a mark.
      have up := ih s (shift p (-1,1,0)) (by unfold via at *; simp only [shift]; omega)
      rw [show via m q s (shift p (-1,1,0)) = via m q s p - 1 by
           simp only [via,shift]; omega,
        show marks q s (shift p (-1,1,0)) = marks q s p by simp [marks,shift]] at up
      have zp := noLoss (shift p (-1,0,1)) (by unfold via at *; simp only [shift]; omega)
      cases s with
      | zero =>
        rw [count,count,if_pos (by trivial),if_pos ok]
        -- With no forced moves left, only the negative z step can use the marked branch.
        have ym := noLoss (shift p (-1,-1,0)) (by unfold via at *; simp only [shift]; omega)
        have zm := ih 0 (shift p (-1,0,-1)) (by unfold via at *; simp only [shift]; omega)
        rw [show via m q 0 (shift p (-1,0,-1)) = via m q 0 p - 1 by
              simp only [via,shift]; omega,
          show marks q 0 (shift p (-1,0,-1)) = marks q 0 p - 1 by
              simp only [marks,shift]; omega] at zm
        omega
      | succ s =>
        rw [count,count,if_pos (by trivial),if_pos ok]
        -- Otherwise the forced move itself uses the marked branch.
        have yz := ih s (shift p (0,1,1)) (by unfold via at *; simp only [shift]; omega)
        rw [show via m q s (shift p (0,1,1)) = via m q (s+1) p - 1 by
             simp only [via,shift]; omega,
          show marks q s (shift p (0,1,1)) = marks q (s+1) p - 1 by
             simp only [marks,shift]; omega] at yz
        omega
    · exact guard_reject m q _ s p h ok

/-- For the delayed pair, clipping the upper y wall can discard at most
this many unrestricted directed walks. For a = 2 the proof also gives
zero loss because the time bound is strict. -/
theorem wall_bound (m a s : Nat) (hm : 7 ≤ m) (ha : a = 2 ∨ a = 3)
    (hs : 2*s+a=m+1) :
    count free (target m a) (4*m-2+s) s (start m a) ≤
      count (fun u : FCC.Point => u.2.1 ≤ 2*(m:Int)) (target m a) (4*m-2+s) s (start m a)
        + Nat.choose (4*m-2+s) (2*s-2) := by
  -- Substitute the specified sites to check that the time budget never exceeds the detour threshold.
  have t := guard_bound m (target m a) (4*m-2+s) s (start m a) (by
    simp only [via,target,start]; omega)
  refine t.trans (Nat.add_le_add_left ?_ _)
  -- At equality the number of marks is twice s minus two. Otherwise the ticket count vanishes.
  rw [tickets]
  split
  · next eq =>
      apply le_of_eq; congr 1
      simp only [via,marks,target,start] at *
      omega
  · exact Nat.zero_le _


/-- For odd m at least seven, imposing the upper y wall alone loses no walks between
`start` and `target` with delay two at this length. Other faces are outside the claim. -/
theorem odd_wall (m s : Nat) (hm : 7 ≤ m) (hs : 2*s+2=m+1) :
    count free (target m 2) (4*m-2+s) s (start m 2) ≤
    count (fun u : FCC.Point => u.2.1 ≤ 2*(m:Int)) (target m 2) (4*m-2+s) s (start m 2) := by
  -- For a equal to two the detour would require two extra steps.
  have t := guard_bound m (target m 2) (4*m-2+s) s (start m 2) (by
    simp only [via,target,start]; omega)
  rw [late _ _ _ (by simp only [via,target,start]; omega),Nat.add_zero] at t
  exact t

end Synergetics.Vacancy.Twist
