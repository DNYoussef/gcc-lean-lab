import Synergetics.GraphQuestions

/-!
# Two applications in which less information suffices

A compressed history on every crystal and reconstruction with one known
axial vacancy and an unknown sufficiently distant second vacancy.

For one site at every positive scale m, `compressed_history`
uses an initial segment and the count at `depth m`, the
integer part of three halves of m. These observations can
include every length through `depth m`. Compare the consecutive
lengths in [FuhlbruckEtAl2024], Theorem 5.1. Here, for sites
in different orbits, the crystal's geometry bounds where an
earlier discrepancy must occur if the last counts agree.

For two sites, `distant_axis` assumes one matching
axial label. In each pair the first coordinate of the
anchor must exceed that of the other site by more than
this terminal length. Early cross walks then vanish.
Compare the group deletion identity in [SunEtAl2021], Lemma 3.
The local argument recovers the other label before
using the test for an axial pair.

References
[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690

[SunEtAl2021] Yang Sun, Wei Zhao and Junjie Zhou.
Structural Interventions in Networks.
Preprint, version 2, 2021. arxiv:2101.12420
-/
set_option autoImplicit false
namespace Synergetics.FCC

/-- Report the initial segment through this index and one final value at D. -/
def cutoff (m : ℕ) :=
  if 300 ≤ depth m then (4 * depth m + 7) / 5
  else min (depth m - 1) ((m + depth m + 1) / 2)

/-- At positive scale the last index of the initial segment precedes the terminal observation. -/
theorem cutoff_lt {m : ℕ} (hm : 0 < m) : cutoff m < depth m := by
  unfold cutoff depth
  split <;> omega

/-- The count at the terminal length and the counts through `cutoff` determine the single-site orbit. -/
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
  -- Use the stronger bound on an earlier discrepancy when depth reaches 300.
  by_cases hn : 300 ≤ depth m
  · obtain ⟨_,t,ht,w⟩ := wide_collision_requires_return hn u v ne q
    exact w (prev t (by rw [cutoff,if_pos hn]; omega))
  obtain ⟨t,ht,early,w⟩ := (collision_requires_return hm le_rfl u v ne q).2
  -- In the smaller case, equality at the last length would suffice if both sites were in the central
  -- cube.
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

/-- For two candidate pairs with matching axial anchor keys and the indicated directed gaps,
equal surviving totals through 4*m force the other two keys to agree. -/
theorem distant_axis (hm : 0 < m) (ha : Inside m a) (hb : Inside m b)
    (hc : Inside m c) (hd : Inside m d) (axis : Axial a) (ac : key a = key c)
    (gap₁ : b.1 + (depth m : ℤ) < a.1) (gap₂ : d.1 + (depth m : ℤ) < c.1) :
    (SamePairTotals m (4*m) a b c d ↔ PairOrbit m a b c d) ∧
    ((crystal m).PairCardsIso a b c d ↔ PairOrbit m a b c d) ∧
    (PairOrbit m a b c d ↔ key b = key d ∧
       Coxeter.Frame.quadrance a b = Coxeter.Frame.quadrance c d) := by
  have ab : a ≠ b := by intro e; rw [e] at gap₁; omega
  have cd : c ≠ d := by intro e; rw [e] at gap₂; omega
  -- Recover the other label from the two coordinate gaps and the history of surviving totals.
  have bd (h : SamePairTotals m (4*m) a b c d) : key b = key d :=
    ((pair_recover_far hm ha hb hc hd ab cd ac gap₁ gap₂
      (show depth m ≤ 4*m by unfold depth; omega)).mp h).1
  have read (z : (crystal m).PairCardsIso a b c d) : SamePairTotals m (4*m) a b c d :=
    fun i _ => (crystal m).pair_card_totals z i
  -- With both labels known the axial test identifies the unordered pair orbit.
  have inferOrbit (h : SamePairTotals m (4*m) a b c d) :=
    (axial_detection hm ha hb hc hd ab cd axis (.inl ⟨ac,bd h⟩)).2.mpr h
  refine ⟨⟨inferOrbit,fun o => read (o.cards hm ha hb)⟩,
    ⟨fun z => inferOrbit (read z),fun o => o.cards hm ha hb⟩,⟨fun o => ?_,fun h => ?_⟩⟩
  · exact ⟨bd (read (o.cards hm ha hb)),orbit_quadrance hm ha hb o⟩
  · exact (axial_detection hm ha hb hc hd ab cd axis (.inl ⟨ac,h.1⟩)).1.mpr h.2

end Synergetics.Vacancy
