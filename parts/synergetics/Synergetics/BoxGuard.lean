import Synergetics.TwistSites

/-!
# Only one transverse wall can affect the exceptional loss

For a state with `s` forced moves still available, use the rotated
coordinates `U = y + z + 2s` and `V = y - z`. The forced move preserves
both, and every ordinary move changes each by one. The start bounds U below.
The target bounds U above. Both constrain V in each direction.

Why keep the number of diagonal moves in the state? A diagonal raises
both transverse coordinates by one, but it also consumes one required
move. The two changes cancel in U. For example, with y = 1, z = 2 and
s = 1, this move takes the state to (2, 3, 0) in these three variables.
Both states have U = 5 and V = -1. An ordinary move instead spends one
unit of the remaining budget n - s and changes each rotated coordinate
by one in absolute value.

For comparison, [BousquetMelouMishna2009], page 3, removes steps across
coordinate axes in a generating function for quarter-plane walks.
Here the bounds from the starting point meet necessary conditions from
the target. They show which wall tests can be dropped for a specified
count. This uses the start, target, step budget and move order of
`TwistBase` and `TwistSites`. It does not classify unrestricted walks.

References
[BousquetMelouMishna2009] Mireille Bousquet-Melou and Marni Mishna.
Walks with small steps in the quarter plane.
Preprint, version 3, 2009. arxiv:0810.4387
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC

/-- Relaxing the predicate cannot lower the count. Induct on the number of remaining moves. -/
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

/-- Discard the box restriction to get an upper bound. -/
theorem clip_le_free (m n s : Nat) (p q : FCC.Point) :
    count (clipped m) q n s p ≤ count free q n s p :=
  count_mono (fun _ _ => trivial) q n s p

/-- Necessary bounds from the endpoint. The upper bound on U alone need not ensure a path. -/
private def canFinish (q : FCC.Point) (n s : Nat) (p : FCC.Point) : Prop :=
  s ≤ n ∧
  p.2.1 + p.2.2 + 2*(s:Int) ≤ q.2.1 + q.2.2 + n - s ∧
  q.2.1 - q.2.2 - n + s ≤ p.2.1 - p.2.2 ∧
  p.2.1 - p.2.2 ≤ q.2.1 - q.2.2 + n - s

/-- If the count is positive, at least one allowed successor can finish at each nonterminal step. -/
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

/-- Keep the longitudinal position, remaining diagonal budget and transverse bounds from the start. -/
private def fromStart (m a n s : Nat) (p : FCC.Point) : Prop :=
  p.1 = -2*(m:Int) + 2 + n - s ∧ p.1 ≤ 2*(m:Int) ∧ 2*s + a ≤ m+1 ∧
  (m:Int) + 2 - (2*(m:Int) - p.1) ≤ p.2.1 + p.2.2 + 2*(s:Int) ∧
  (a:Int) - 1 - (2*(m:Int) - p.1) ≤ p.2.1 - p.2.2 ∧
  p.2.1 - p.2.2 ≤ (a:Int) - 1 + (2*(m:Int) - p.1)

/-- For the target orientation the start and finish bounds leave only the upper y test to supply. -/
private theorem no_other_wall {m a n s : Nat} {p : FCC.Point}
    (hp : fromStart m a n s p) (hy : p.2.1 ≤ 2*(m:Int))
    (hq : canFinish (target m a) n s p) : clipped m p := by
  simp only [canFinish,target] at hq
  unfold fromStart at hp
  unfold clipped peak
  omega

/-- A nonzero contribution with just the upper y test also survives all box tests. -/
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

/-- For the prescribed family the upper bound on y gives the same count as all
box tests together. This equality alone does not assert a positive loss. -/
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


/-- For the other endpoint, the two sets of bounds already force every box inequality. -/
private theorem no_wall {m a n s : Nat} {p : FCC.Point} (ha : 2 ≤ a)
    (hp : fromStart m a n s p) (hq : canFinish (other m a) n s p) :
    clipped m p := by
  simp only [canFinish,other] at hq
  unfold fromStart at hp
  unfold clipped peak
  omega

/-- Show that no successful continuation in the free recurrence is lost to clipping. -/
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

/-- For the other orientation clipping preserves the free count. A wall may be touched. -/
theorem clip_other (m a s : Nat) (hm : 7 ≤ m) (ha : a = 2 ∨ a = 3)
    (hs : 2*s+a=m+1) :
    count (clipped m) (other m a) (4*m-2+s) s (start m a) =
    count free (other m a) (4*m-2+s) s (start m a) := by
  refine Nat.le_antisymm (clip_le_free ..) (keep_all (by omega) ?_)
  simp only [fromStart,start]
  omega

end Synergetics.Vacancy.Twist
