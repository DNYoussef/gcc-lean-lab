import Synergetics.DoubleRenewal
import Synergetics.WalkHistory

/-!
# First differences without a prior match of endpoint classes

One round of rooted history controls one further round of closed walks.
In particular, four sequences in the FCC model satisfy a reconstruction
rule. The rooted histories at the two sites, the intact walks connecting
them and the global totals after deleting them are linked so that any
three determine the fourth at the same horizon.

Compare two pairs of distinct sites at positive scale. Track the
rooted walks from each endpoint, the walks joining the endpoints
and the total walks left after removing both sites. Agreement of
any three histories through a common length forces agreement of
the fourth by `pair_three_of_four`.

[SunEtAl2021], Lemma 3, equation (16), gives a matrix formula for
the loss on deleting a group. For two sites, its entries involve
both rooted counts and the connecting and return counts. Here
`returns_of_earlier_walks` supplies the extra round of return data
from shorter rooted walks in this crystal. Suppose a and c have
the same key. If a lies more than the site threshold ahead of b
in the first coordinate and c lies that far ahead of d, the cross
counts vanish through that threshold. By `pair_recover_far`,
matching surviving totals at least through that depth then forces
b and d to have the same key.

References
[SunEtAl2021] Yang Sun, Wei Zhao and Junjie Zhou.
Structural Interventions in Networks.
Preprint, version 2, 2021. arxiv:2101.12420
-/
set_option autoImplicit false
namespace Synergetics.Vacancy
open Synergetics.FCC Synergetics.FCC.History

variable {m n : Nat} {a b c d : FCC.Point}

/-- The geometric witness extends a rooted history by one round for
the purpose of comparing returns. -/
theorem returns_of_earlier_walks (hm : 0 < m) (ha : Inside m a) (hc : Inside m c)
    (prev : ∀ i < n, walks m i a = walks m i c) :
    ∀ i ≤ n, (crystal m).returns a i = (crystal m).returns c i := by
  by_cases eq : key a = key c
  · exact (endpoint_match_of_key ha hc eq n).2
  have ax := (key_valid m a).mpr ha
  have cx := (key_valid m c).mpr hc
  have ia := point_valid ax
  have ic := point_valid cx
  -- The first possible rooted split cannot precede the common prefix.
  obtain ⟨t,_,ne,loc⟩ := witness hm ax cx eq
  have le : n ≤ t := by
    by_contra h
    apply ne
    rw [← walks_repr,← walks_repr]
    exact prev t (by omega)
  -- At small lengths use the degree for two-step returns. The other case uses local neighborhoods.
  rcases loc with small | near
  · have step : ∀ i ≤ 1, (crystal m).returns a i = (crystal m).returns c i := by
      apply local_returns ha hc
      intro r hr
      have h : r = (0,0,0) := reach_start hr
      simp only [h,show ∀ v, shift v (0,0,0) = v by intro v; simp [shift],ha,hc]
    intro i hi
    by_cases h : i ≤ 1
    · exact step i h
    rw [show i = 2 by omega,(crystal m).returns_two ((mem_crystal ..).mpr ha),
      (crystal m).returns_two ((mem_crystal ..).mpr hc),paths_walks ha,paths_walks hc]
    exact prev 1 (by omega)
  · intro i hi
    exact ((endpoint_match_of_key ha ia (key_point ax).symm n).2 i hi).trans
      ((local_returns ia ic near i (hi.trans le)).trans
        ((endpoint_match_of_key ic hc (key_point cx) n).2 i hi))

/-- The signed change in the surviving total is twice the change in
cross walks minus twice the sum of the changes in rooted counts. This
holds at the first deviation of any of the three intact sequences. -/
theorem pair_combined_difference (hm : 0 < m)
    (ha : Inside m a) (hb : Inside m b) (hc : Inside m c) (hd : Inside m d)
    (hab : a ≠ b) (hcd : c ≠ d)
    (pa : ∀ i < n, walks m i a = walks m i c)
    (pb : ∀ i < n, walks m i b = walks m i d)
    (px : ∀ i < n, (crystal m).hit b i a = (crystal m).hit d i c) :
    deletedPair m a b n + 2*(walks m n a + walks m n b + (crystal m).hit d n c) =
    deletedPair m c d n + 2*(walks m n c + walks m n d + (crystal m).hit b n a) := by
  have z := (crystal m).pair_combined_difference ((mem_crystal ..).mpr ha)
    ((mem_crystal ..).mpr hb) ((mem_crystal ..).mpr hc) ((mem_crystal ..).mpr hd)
    hab hcd n (returns_of_earlier_walks hm ha hc pa) (returns_of_earlier_walks hm hb hd pb)
    (fun i hi => by rw [paths_walks ha, paths_walks hc, pa i hi])
    (fun i hi => by rw [paths_walks hb, paths_walks hd, pb i hi]) px
  simpa only [deletedPair,paths_walks ha,paths_walks hb,paths_walks hc,paths_walks hd] using z

/-- Equal cross histories in the intact parent graph. -/
def SameCross (m n : Nat) (a b c d : FCC.Point) : Prop :=
  ∀ i ≤ n, (crystal m).hit b i a = (crystal m).hit d i c

/-- Equal global histories in the graphs after removing both vacancies. -/
def SamePairTotals (m n : Nat) (a b c d : FCC.Point) : Prop :=
  ∀ i ≤ n, deletedPair m a b i = deletedPair m c d i

/-- Agreement of any three of the four histories forces all four to agree,
at every finite depth. The three inputs may be chosen freely. -/
theorem pair_three_of_four (hm : 0 < m)
    (ha : Inside m a) (hb : Inside m b) (hc : Inside m c) (hd : Inside m d)
    (hab : a ≠ b) (hcd : c ≠ d) (n : Nat) :
    let A := SameWalk m n a c
    let B := SameWalk m n b d
    let X := SameCross m n a b c d
    let Y := SamePairTotals m n a b c d
    ((A ∧ B ∧ X) ∨ (A ∧ B ∧ Y) ∨ (A ∧ X ∧ Y) ∨ (B ∧ X ∧ Y)) → A ∧ B ∧ X ∧ Y := by
  intro A B X Y given
  -- Recover each new coefficient from the balance after all four shorter histories agree.
  have allEq (i : Nat) (hi : i ≤ n) :
      walks m i a = walks m i c ∧ walks m i b = walks m i d ∧
      (crystal m).hit b i a = (crystal m).hit d i c ∧
      deletedPair m a b i = deletedPair m c d i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have old (j : Nat) (hj : j < i) := ih j hj (hj.le.trans hi)
      have step := pair_combined_difference (n := i) hm ha hb hc hd hab hcd
        (fun j hj => (old j hj).1) (fun j hj => (old j hj).2.1)
        (fun j hj => (old j hj).2.2.1)
      rcases given with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩ <;>
        have p₁ := p i hi <;> have p₂ := q i hi <;> have p₃ := r i hi <;> omega
  exact ⟨fun i hi => (allEq i hi).1,fun i hi => (allEq i hi).2.1,
    fun i hi => (allEq i hi).2.2.1,fun i hi => (allEq i hi).2.2.2⟩

/-- Suppose one key matches and the cross counts agree through the single-site
threshold. For any horizon at least that long, the surviving totals agree through
the horizon exactly when the second key matches and the cross counts agree
through the horizon. -/
theorem pair_recover_second (hm : 0 < m)
    (ha : Inside m a) (hb : Inside m b) (hc : Inside m c) (hd : Inside m d)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : key a = key c)
    (hx : SameCross m (depth m) a b c d) (hn : depth m ≤ n) :
    SamePairTotals m n a b c d ↔ key b = key d ∧ SameCross m n a b c d := by
  constructor
  · intro h
    -- First use the three known histories up to the single-site threshold.
    have allEq := pair_three_of_four hm ha hb hc hd hab hcd (depth m)
      (.inr (.inr (.inl ⟨fun i _ => orbit_invariant m i hac,hx,fun i hi => h i (hi.trans hn)⟩)))
    have hbd := history_separates hm b d hb hd allEq.2.1
    exact ⟨hbd,(pair_history_iff_hit ha hb hc hd hab hcd hac hbd n).mp h⟩
  · rintro ⟨hbd,r⟩
    exact (pair_history_iff_hit ha hb hc hd hab hcd hac hbd n).mpr r

/-- A coordinate gap in each candidate pair makes the preliminary
cross-history condition automatic. -/
theorem pair_recover_far (hm : 0 < m)
    (ha : Inside m a) (hb : Inside m b) (hc : Inside m c) (hd : Inside m d)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : key a = key c)
    (gap₁ : b.1 + (depth m : Int) < a.1) (gap₂ : d.1 + (depth m : Int) < c.1)
    (hn : depth m ≤ n) :
    SamePairTotals m n a b c d ↔ key b = key d ∧ SameCross m n a b c d := by
  refine pair_recover_second hm ha hb hc hd hab hcd hac ?_ hn
  intro i hi
  rw [hit_far (show b.1 + (i:Int) < a.1 by omega),
    hit_far (show d.1 + (i:Int) < c.1 by omega)]


/-- If one endpoint already matches but the other does not, a collision
through the site threshold forces the cross count to change at exactly the
first local split. It must change by exactly the same nonzero amount. -/
theorem pair_cancellation (hm : 0 < m)
    (ha : Inside m a) (hb : Inside m b) (hc : Inside m c) (hd : Inside m d)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : key a = key c) (hbd : key b ≠ key d)
    (same : SamePairTotals m (depth m) a b c d) :
    ∃ t ≤ depth m, (∀ i < t, walks m i b = walks m i d) ∧
      (∀ i < t, (crystal m).hit b i a = (crystal m).hit d i c) ∧
      walks m t b ≠ walks m t d ∧ (crystal m).hit b t a ≠ (crystal m).hit d t c ∧
      walks m t b + (crystal m).hit d t c = walks m t d + (crystal m).hit b t a := by
  have someDiff : ∃ i, i ≤ depth m ∧ walks m i b ≠ walks m i d := by
    by_contra! eq
    exact hbd (history_separates hm b d hb hd eq)
  -- Use the earliest difference at the unmatched endpoint to locate the forced change in cross counts.
  let t := Nat.find someDiff
  have first : t ≤ depth m ∧ walks m t b ≠ walks m t d := Nat.find_spec someDiff
  have prev : ∀ i < t, walks m i b = walks m i d := by
    intro i hi
    by_contra ne
    exact Nat.find_min someDiff hi ⟨hi.le.trans first.1,ne⟩
  have old (i : Nat) (hi : i < t) : (crystal m).hit b i a = (crystal m).hit d i c :=
    (pair_three_of_four hm ha hb hc hd hab hcd i (.inr (.inl
      ⟨fun j _ => orbit_invariant m j hac,fun j hj => prev j (by omega),
       fun j hj => same j (by omega)⟩))).2.2.1 i le_rfl
  have bal := pair_combined_difference hm ha hb hc hd hab hcd
    (fun i _ => orbit_invariant m i hac) prev old
  rw [same t first.1,orbit_invariant m t hac] at bal
  exact ⟨t,first.1,prev,old,first.2,by omega,by omega⟩

end Synergetics.Vacancy
