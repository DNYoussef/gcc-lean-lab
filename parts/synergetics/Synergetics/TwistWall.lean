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
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC

/-- A Pascal coefficient with an integer lower index and a time constraint. -/
private def tickets (n : Nat) (t k : Int) : Nat :=
  if (n:Int) = t ∧ 0 ≤ k then Nat.choose n k.toNat else 0

private theorem late (n : Nat) (t k : Int) (h : (n:Int) < t) : tickets n t k = 0 := by
  rw [tickets, if_neg (by omega)]

private theorem advance (n : Nat) (t k : Int) :
    tickets (n+1) t k = tickets n (t-1) (k-1) + tickets n (t-1) k := by
  by_cases ht : ((n+1:Nat):Int) = t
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

private def finish (q : FCC.Point) (s : Nat) (p : FCC.Point) : Int :=
  p.2.1-q.2.1 + (p.2.2-q.2.2) + 3*(s:Int)

private def via (m : Nat) (q : FCC.Point) (s : Nat) (p : FCC.Point) : Int :=
  4*(m:Int) + 2 - p.2.1 - q.2.1 + (p.2.2-q.2.2) + (s:Int)

private def marks (q : FCC.Point) (s : Nat) (p : FCC.Point) : Int :=
  p.2.2-q.2.2 + 2*(s:Int)

private theorem end_bound (q : FCC.Point) (n s : Nat) (p : FCC.Point)
    (h : (n:Int) ≤ finish q s p) :
    count free q n s p ≤ tickets n (finish q s p) (marks q s p) := by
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
      have up : ∀ v : FCC.Point, (n:Int) < finish q 0 v → count free q n 0 v = 0 := by
        intro v hv
        have t := ih 0 v hv.le
        rw [late _ _ _ hv] at t
        omega
      rw [up _ (by unfold finish at *; simp only [shift]; omega),
        up _ (by unfold finish at *; simp only [shift]; omega)]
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
      have up : ∀ v : FCC.Point, (n:Int) < finish q (s+1) v → count free q n (s+1) v = 0 := by
        intro v hv
        have t := ih (s+1) v hv.le
        rw [late _ _ _ hv] at t
        omega
      rw [up _ (by unfold finish at *; simp only [shift]; omega),
        up _ (by unfold finish at *; simp only [shift]; omega)]
      have yz := ih s (shift p (0,1,1)) (by unfold finish at *; simp only [shift]; omega)
      rw [show finish q s (shift p (0,1,1)) = finish q (s+1) p - 1 by
          simp only [finish,shift]; omega,
        show marks q s (shift p (0,1,1)) = marks q (s+1) p - 1 by
          simp only [marks,shift]; omega] at yz
      omega

private def guardY (m : Nat) (p : FCC.Point) : Prop := p.2.1 ≤ 2*(m:Int)

private theorem guard_reject (m : Nat) (q : FCC.Point) (n s : Nat) (p : FCC.Point)
    (h : (n:Int) ≤ via m q s p) (no : ¬ guardY m p) :
    count free q n s p ≤ count (guardY m) q n s p +
      tickets n (via m q s p) (marks q s p) := by
  have e : via m q s p ≤ finish q s p := by
    unfold guardY at no
    unfold via finish
    omega
  have f := end_bound q n s p (h.trans e)
  rcases e.eq_or_lt with a|b
  · rw [a]
    omega
  · rw [late _ _ _ (h.trans_lt b)] at f
    omega

private theorem guard_bound (m : Nat) (q : FCC.Point) (n s : Nat) (p : FCC.Point)
    (h : (n:Int) ≤ via m q s p) :
    count free q n s p ≤ count (guardY m) q n s p +
      tickets n (via m q s p) (marks q s p) := by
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
      have noLoss : ∀ v : FCC.Point, (n:Int) < via m q s v →
          count free q n s v ≤ count (guardY m) q n s v := by
        intro v hv
        have t := ih s v hv.le
        rw [late _ _ _ hv] at t
        omega
      have up := ih s (shift p (-1,1,0)) (by unfold via at *; simp only [shift]; omega)
      rw [show via m q s (shift p (-1,1,0)) = via m q s p - 1 by
           simp only [via,shift]; omega,
        show marks q s (shift p (-1,1,0)) = marks q s p by simp [marks,shift]] at up
      have zp := noLoss (shift p (-1,0,1)) (by unfold via at *; simp only [shift]; omega)
      cases s with
      | zero =>
        rw [count,count,if_pos (by trivial),if_pos ok]
        have ym := noLoss (shift p (-1,-1,0)) (by unfold via at *; simp only [shift]; omega)
        have zm := ih 0 (shift p (-1,0,-1)) (by unfold via at *; simp only [shift]; omega)
        rw [show via m q 0 (shift p (-1,0,-1)) = via m q 0 p - 1 by
              simp only [via,shift]; omega,
          show marks q 0 (shift p (-1,0,-1)) = marks q 0 p - 1 by
              simp only [marks,shift]; omega] at zm
        omega
      | succ s =>
        rw [count,count,if_pos (by trivial),if_pos ok]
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
  have t := guard_bound m (target m a) (4*m-2+s) s (start m a) (by
    simp only [via,target,start]; omega)
  refine t.trans (Nat.add_le_add_left ?_ _)
  rw [tickets]
  split
  · next eq =>
      apply le_of_eq; congr 1
      simp only [via,marks,target,start] at *
      omega
  · exact Nat.zero_le _


/-- For odd scales there is no correction to the binomial formula. -/
theorem odd_wall (m s : Nat) (hm : 7 ≤ m) (hs : 2*s+2=m+1) :
    count free (target m 2) (4*m-2+s) s (start m 2) ≤
    count (fun u : FCC.Point => u.2.1 ≤ 2*(m:Int)) (target m 2) (4*m-2+s) s (start m 2) := by
  have t := guard_bound m (target m 2) (4*m-2+s) s (start m 2) (by
    simp only [via,target,start]; omega)
  rw [late _ _ _ (by simp only [via,target,start]; omega),Nat.add_zero] at t
  exact t

end Synergetics.Vacancy.Twist
