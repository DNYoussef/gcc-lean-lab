import Synergetics.GraphQuestions

/-!
# Two applications in which less information suffices

A compressed history on every crystal and reconstruction with one known
axial vacancy and an unknown sufficiently distant second vacancy.
-/
set_option autoImplicit false
namespace Synergetics.FCC

/-- Report the initial segment through this index and one final value at D. -/
def cutoff (m : ℕ) :=
  if 300 ≤ depth m then (4 * depth m + 7) / 5
  else min (depth m - 1) ((m + depth m + 1) / 2)

theorem cutoff_lt {m : ℕ} (hm : 0 < m) : cutoff m < depth m := by
  unfold cutoff depth
  split <;> omega

theorem compressed_history {m : ℕ} (hm : 0 < m) {a b : Point}
    (ha : Inside m a) (hb : Inside m b) :
    SameOrbit m a b ↔ walks m (depth m) a = walks m (depth m) b ∧
      ∀ t ≤ cutoff m, walks m t a = walks m t b := by
  rw [orbit_iff_key_all hm ha hb]
  refine ⟨fun k => ⟨orbit_invariant m _ k,fun _ _ => orbit_invariant m _ k⟩,?_⟩
  rintro ⟨final,old⟩
  by_contra ne
  have q : quotient m (depth m) (key a) = quotient m (depth m) (key b) := by
    rw [quotient_correct,quotient_correct,final]
  have u := (key_valid m a).mpr ha
  have v := (key_valid m b).mpr hb
  have prev (t : ℕ) (ht : t ≤ cutoff m) : quotient m t (key a) = quotient m t (key b) := by
    rw [quotient_correct,quotient_correct,old t ht]
  by_cases hn : 300 ≤ depth m
  · obtain ⟨_,t,ht,w⟩ := wide_collision_requires_return hn u v ne q
    exact w (prev t (by rw [cutoff,if_pos hn]; omega))
  obtain ⟨t,ht,early,w⟩ := (collision_requires_return hm le_rfl u v ne q).2
  have outer : 2*m < max (key a).1 (key b).1 + depth m := by
    by_contra! far
    apply ne
    apply (terminal_cube_iff_key ha hb _ _).mp final
    all_goals unfold InCube; simp only [key] at far; omega
  exact w (prev t (by rw [cutoff,if_neg hn]; omega))

end Synergetics.FCC

namespace Synergetics.Vacancy
open FCC Wave
variable {m : ℕ} {a b c d : FCC.Point}

/-- A matched axis anchor can be given as one key. The other two
endpoint keys are *inferred*, provided each hole is far from its anchor. -/
theorem distant_axis (hm : 0 < m) (ha : Inside m a) (hb : Inside m b)
    (hc : Inside m c) (hd : Inside m d) (axis : Axial a) (ac : key a = key c)
    (gap₁ : b.1 + (depth m : ℤ) < a.1) (gap₂ : d.1 + (depth m : ℤ) < c.1) :
    (SamePairTotals m (4*m) a b c d ↔ PairOrbit m a b c d) ∧
    ((crystal m).PairCardsIso a b c d ↔ PairOrbit m a b c d) ∧
    (PairOrbit m a b c d ↔ key b = key d ∧
       Coxeter.Frame.quadrance a b = Coxeter.Frame.quadrance c d) := by
  have ab : a ≠ b := by intro e; rw [e] at gap₁; omega
  have cd : c ≠ d := by intro e; rw [e] at gap₂; omega
  have bd (h : SamePairTotals m (4*m) a b c d) : key b = key d :=
    ((pair_recover_far hm ha hb hc hd ab cd ac gap₁ gap₂
      (show depth m ≤ 4*m by unfold depth; omega)).mp h).1
  have read (z : (crystal m).PairCardsIso a b c d) : SamePairTotals m (4*m) a b c d :=
    fun i _ => (crystal m).pair_card_totals z i
  have inferOrbit (h : SamePairTotals m (4*m) a b c d) :=
    (axial_detection hm ha hb hc hd ab cd axis (.inl ⟨ac,bd h⟩)).2.mpr h
  refine ⟨⟨inferOrbit,fun o => read (o.cards hm ha hb)⟩,
    ⟨fun z => inferOrbit (read z),fun o => o.cards hm ha hb⟩,⟨fun o => ?_,fun h => ?_⟩⟩
  · exact ⟨bd (read (o.cards hm ha hb)),orbit_quadrance hm ha hb o⟩
  · exact (axial_detection hm ha hb hc hd ab cd axis (.inl ⟨ac,h.1⟩)).1.mpr h.2

end Synergetics.Vacancy
