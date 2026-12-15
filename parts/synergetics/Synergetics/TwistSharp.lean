import Synergetics.TwistDelay
import Synergetics.TwistCount
import Synergetics.TwistGap
import Synergetics.TwistWall
import Synergetics.BoxLoss
import Synergetics.BoxGuard

/-!
# Exact first distinction for quarter-turned two-vacancy cards

This refutes the proposed universal depth 4m. The maximum of the two
proved lower bounds need not be sufficient for every unordered pair.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy
open Synergetics.FCC

variable {m a s n : Nat}
namespace Twist

theorem valid_exists (hm : 7 ≤ m) : ∃ a s, Valid m a s := by
  by_cases h : m % 2 = 1
  · exact ⟨2,(m-1)/2,hm,Or.inl rfl,by omega⟩
  · exact ⟨3,(m-2)/2,hm,Or.inr rfl,by omega⟩

theorem bad_strict (e : Valid m a s) :
    count (clipped m) (other m a) (4*m-2+s) s (start m a) <
    count (clipped m) (target m a) (4*m-2+s) s (start m a) := by
  obtain ⟨hm,ha,hs⟩ := e
  have u := wall_bound m a s hm ha hs
  rw [clip_eq_y m a s hm ha hs, count_target m a s hm ha hs] at u
  have l := clip_le_free m (4*m-2+s) s (start m a) (other m a)
  rw [count_other m a s hm ha hs] at l
  have g := strict_gap m a s hm ha hs
  omega

theorem hits_split (e : Valid m a s) :
    (crystal m).hit (target m a) (first m) (start m a) <
    (crystal m).hit (other m a) (first m) (start m a) := by
  have hp := (sites e).1
  have loss (w : FCC.Point) (hw : w = target m a ∨ w = other m a) :
      (crystal m).hit w (4*m-2+s) (start m a) +
        count (clipped m) w (4*m-2+s) s (start m a) =
      boxHit m w (4*m-2+s) (start m a) := by
    apply hit_loss hp
    all_goals rcases hw with rfl|rfl <;> simp only [Valid,start,target,other] at * <;> omega
  rw [first_eq e]
  have x := loss _ (.inl rfl)
  have y := loss _ (.inr rfl)
  rw [box_identical] at x
  have z := bad_strict e
  omega

theorem deleted_split (e : Valid m a s) :
    deletedPair m (start m a) (target m a) (first m) <
    deletedPair m (start m a) (other m a) (first m) := by
  obtain ⟨hp,hq,hr,hpq,hpr⟩ := sites e
  have x := pair_first_difference hp hq hp hr hpq hpr rfl (same_key m a) (first m)
    (fun _ hi => hits_before e hi)
  have z := hits_split e
  omega

theorem different_cards (e : Valid m a s) :
    ¬ (crystal m).PairCardsIso (start m a) (target m a) (start m a) (other m a) := by
  intro iso
  exact (Nat.ne_of_lt (deleted_split e)) ((crystal m).pair_card_totals iso (first m))

theorem different_pairs (e : Valid m a s) :
    ¬ PairOrbit m (start m a) (target m a) (start m a) (other m a) := by
  intro same
  obtain ⟨hp,hq,hr,_⟩ := sites e
  have eq := same.hit hp hq (first m)
  have x := (mem_crystal ..).mpr hp
  rw [← (crystal m).hit_symm x ((mem_crystal ..).mpr hq),
      ← (crystal m).hit_symm x ((mem_crystal ..).mpr hr)] at eq
  have g := hits_split e
  omega

end Twist

def pairDepth (m : Nat) := max (4*m) (Twist.first m)

theorem pair_lower_bound_revised (hm : 0 < m) (hn : n < pairDepth m) : ¬ PairDetects m n := by
  by_cases h : n < 4*m
  · exact pair_lower_bound hm h
  have hi : n < Twist.first m := by unfold pairDepth at hn; omega
  obtain ⟨a,s,e⟩ := Twist.valid_exists (m := m) (by unfold Twist.first at hi; omega)
  obtain ⟨hp,hq,hr,hpq,hpr⟩ := Twist.sites e
  intro test
  exact Twist.different_pairs e (test _ _ _ _ hp hq hp hr hpq hpr
    (fun _ hk => Twist.deleted_before e (lt_of_le_of_lt hk hi)))

theorem four_m_fails (hm : 7 ≤ m) : ¬ PairDetects m (4*m) :=
  pair_lower_bound_revised (by omega) (by unfold pairDepth Twist.first; omega)

theorem four_m_refuted : ¬ ∀ m, 0 < m → PairDetects m (4*m) :=
  fun h => four_m_fails (m := 7) le_rfl (h 7 (by decide))

/-- Even the weaker goal of classifying just the surviving graphs fails below this depth. -/
theorem ambiguous_cards (hm : 0 < m) (hn : n < pairDepth m) :
    ∃ p q r, Inside m p ∧ Inside m q ∧ Inside m r ∧ p ≠ q ∧ p ≠ r ∧
      (∀ i ≤ n, deletedPair m p q i = deletedPair m p r i) ∧
      ¬ (crystal m).PairCardsIso p q p r := by
  by_cases h : n < 4*m
  · exact ⟨_,_,_,east_inside m,west_inside m,opposite_inside m,
      by simp only [east,west,ne_eq,Prod.mk.injEq]; omega,
      by simp only [east,opposite,ne_eq,Prod.mk.injEq]; omega,
      fun _ hk => pair_tie hm (lt_of_le_of_lt hk h),pair_cards_differ hm⟩
  have hi : n < Twist.first m := by unfold pairDepth at hn; omega
  obtain ⟨a,s,e⟩ := Twist.valid_exists (m := m) (by unfold Twist.first at hi; omega)
  obtain ⟨hp,hq,hr,hpq,hpr⟩ := Twist.sites e
  exact ⟨_,_,_,hp,hq,hr,hpq,hpr,fun _ hk => Twist.deleted_before e (lt_of_le_of_lt hk hi),
    Twist.different_cards e⟩

end Synergetics.Vacancy
