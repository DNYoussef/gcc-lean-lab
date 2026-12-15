import Synergetics.TwistSites

/-!
# Only one transverse wall can affect the exceptional loss

For a state with `s` forced moves still available, use the rotated
coordinates `U = y + z + 2s` and `V = y - z`. The forced move preserves
both, and every ordinary move changes each by one. We only need the
lower bounds from the start on U and V, and the upper bound on U and
both bounds on V from the target.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC

private theorem count_mono {P Q : FCC.Point → Prop} (h : ∀ p, P p → Q p)
    (q : FCC.Point) (n s : Nat) (p : FCC.Point) : count P q n s p ≤ count Q q n s p := by
  induction n generalizing s p with
  | zero =>
    rw [count,count]
    split
    · next hp => rw [if_pos ⟨h _ hp.1,hp.2⟩]
    · exact Nat.zero_le _
  | succ n ih =>
    by_cases e : P p
    · cases s with
      | zero =>
        rw [count,count,if_pos e,if_pos (h _ e)]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _ _) (ih _ _))
          (ih _ _)) (ih _ _)
      | succ s =>
        rw [count,count,if_pos e,if_pos (h _ e)]
        exact Nat.add_le_add (Nat.add_le_add (ih _ _) (ih _ _)) (ih _ _)
    · cases s <;> rw [count,if_neg e] <;> exact Nat.zero_le _

theorem clip_le_free (m n s : Nat) (p q : FCC.Point) :
    count (clipped m) q n s p ≤ count free q n s p :=
  count_mono (fun _ _ => trivial) q n s p

private def canFinish (q : FCC.Point) (n s : Nat) (p : FCC.Point) : Prop :=
  s ≤ n ∧
  p.2.1 + p.2.2 + 2*(s:Int) ≤ q.2.1 + q.2.2 + n - s ∧
  q.2.1 - q.2.2 - n + s ≤ p.2.1 - p.2.2 ∧
  p.2.1 - p.2.2 ≤ q.2.1 - q.2.2 + n - s

private theorem finish_bounds {P : FCC.Point → Prop} {q : FCC.Point}
    {n s : Nat} {p : FCC.Point} (nz : count P q n s p ≠ 0) : canFinish q n s p := by
  induction n generalizing s p with
  | zero =>
    rw [count] at nz
    split at nz
    · next e =>
      obtain ⟨_,rfl,rfl⟩ := e
      unfold canFinish
      omega
    · exact (nz rfl).elim
  | succ n ih =>
    by_contra no
    cases s <;> rw [count] at nz <;> split at nz
    · apply nz
      simp only [Nat.add_eq_zero_iff]
      repeat' constructor
      all_goals
        by_contra e
        have bound := ih e
        simp only [canFinish,shift] at no bound
        omega
    · exact nz rfl
    · apply nz
      simp only [Nat.add_eq_zero_iff]
      repeat' constructor
      all_goals
        by_contra e
        have bound := ih e
        simp only [canFinish,shift] at no bound
        omega
    · exact nz rfl

private def fromStart (m a n s : Nat) (p : FCC.Point) : Prop :=
  p.1 = -2*(m:Int) + 2 + n - s ∧ p.1 ≤ 2*(m:Int) ∧ 2*s + a ≤ m+1 ∧
  (m:Int) + 2 - (2*(m:Int) - p.1) ≤ p.2.1 + p.2.2 + 2*(s:Int) ∧
  (a:Int) - 1 - (2*(m:Int) - p.1) ≤ p.2.1 - p.2.2 ∧
  p.2.1 - p.2.2 ≤ (a:Int) - 1 + (2*(m:Int) - p.1)

private theorem no_other_wall {m a n s : Nat} {p : FCC.Point}
    (hp : fromStart m a n s p) (hy : p.2.1 ≤ 2*(m:Int))
    (hq : canFinish (target m a) n s p) : clipped m p := by
  simp only [canFinish,target] at hq
  unfold fromStart at hp
  unfold clipped peak
  omega

private theorem keep_y {m a n s : Nat} {p : FCC.Point} (hp : fromStart m a n s p) :
    count (fun u : FCC.Point => u.2.1 ≤ 2*(m:Int)) (target m a) n s p ≤
      count (clipped m) (target m a) n s p := by
  induction n generalizing p s with
  | zero =>
    rw [count,count]
    split
    · next h =>
      have close : canFinish (target m a) 0 s p := by
        rw [h.2.1,h.2.2]
        unfold canFinish
        omega
      rw [if_pos ⟨no_other_wall hp h.1 close,h.2⟩]
    · exact Nat.zero_le _
  | succ n ih =>
    by_cases nz : count (fun u : FCC.Point => u.2.1 ≤ 2*(m:Int))
          (target m a) (n+1) s p = 0
    · rw [nz]
      exact Nat.zero_le _
    have close := finish_bounds nz
    by_cases e : p.2.1 ≤ 2*(m:Int)
    · have clip := no_other_wall hp e close
      cases s <;> rw [count,count,if_pos e,if_pos clip]
      all_goals
        repeat' apply Nat.add_le_add
        all_goals
          apply ih
          simp only [fromStart,shift] at hp ⊢
          omega
    · cases s <;> rw [count,if_neg e] <;> exact Nat.zero_le _

/-- For the prescribed family the only possible lost box walks
in the directed recurrence cross the upper y wall. -/
theorem clip_eq_y (m a s : Nat) (hm : 7 ≤ m) (ha : a = 2 ∨ a = 3)
    (hs : 2*s+a=m+1) :
    count (fun u : FCC.Point => u.2.1 ≤ 2*(m:Int)) (target m a) (4*m-2+s) s (start m a) =
    count (clipped m) (target m a) (4*m-2+s) s (start m a) := by
  apply Nat.le_antisymm
  · apply keep_y
    simp only [fromStart,start]
    rcases ha with rfl|rfl <;> omega
  · apply count_mono
    intro p hp
    unfold clipped peak at hp
    omega


private theorem no_wall {m a n s : Nat} {p : FCC.Point} (ha : 2 ≤ a)
    (hp : fromStart m a n s p) (hq : canFinish (other m a) n s p) :
    clipped m p := by
  simp only [canFinish,other] at hq
  unfold fromStart at hp
  unfold clipped peak
  omega

private theorem keep_all {m a n s : Nat} {p : FCC.Point} (ha : 2 ≤ a)
    (hp : fromStart m a n s p) :
    count free (other m a) n s p ≤ count (clipped m) (other m a) n s p := by
  induction n generalizing p s with
  | zero =>
    rw [count,count]
    split
    · next h =>
      have close : canFinish (other m a) 0 s p := by
        rw [h.2.1,h.2.2]
        unfold canFinish
        omega
      rw [if_pos ⟨no_wall ha hp close,h.2⟩]
    · exact Nat.zero_le _
  | succ n ih =>
    by_cases nz : count free (other m a) (n+1) s p = 0
    · rw [nz]
      exact Nat.zero_le _
    have clip := no_wall ha hp (finish_bounds nz)
    cases s <;> rw [count,count,if_pos (by trivial),if_pos clip]
    all_goals
      repeat' apply Nat.add_le_add
      all_goals
        apply ih
        simp only [fromStart,shift] at hp ⊢
        omega

/-- For the other orientation neither transverse wall is reached. -/
theorem clip_other (m a s : Nat) (hm : 7 ≤ m) (ha : a = 2 ∨ a = 3)
    (hs : 2*s+a=m+1) :
    count (clipped m) (other m a) (4*m-2+s) s (start m a) =
    count free (other m a) (4*m-2+s) s (start m a) := by
  refine Nat.le_antisymm (clip_le_free ..) (keep_all (by omega) ?_)
  simp only [fromStart,start]
  omega

end Synergetics.Vacancy.Twist
