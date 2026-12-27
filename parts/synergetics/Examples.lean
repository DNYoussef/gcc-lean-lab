import Synergetics

/-! Small checks of the public API. Run with `lake env lean parts/synergetics/Examples.lean`. -/
open Synergetics
open Synergetics.Lattice

example (s : Finset Point) (h : (interior (convexHull ℝ (s : Set Point))).Nonempty) :
    6 ≤ (pairs s).card := (enclosing_pairs s h).2

example : (pairs (Finset.univ : Finset (Fin 4))).card = 6 := by
  rw [pair_count, Finset.card_univ, Fintype.card_fin]

example (a b c d : Point) :
    relativeVolume (Flags.chamber a b c d) = tv a b c d / 24 :=
  Flags.chamber_volume a b c d

example : Dissection Mite.whole Mite.pieces := Mite.dissection

example : relativeVolume Mite.B = relativeVolume Mite.A₂ := by
  rw [Mite.volumes.1, Mite.volumes.2.2.1]

example : {p : Site | shortest 0 p}.ncard = 1 := by rw [distance_count]; decide

example : {p : Site | shortest 3 p}.ncard = 92 := by rw [distance_count]; decide

example : Shells.cluster 3 = 147 := Shells.third_shell.2.2.2.1

example : (shell 100).ncard = 100002 := by rw [shell_count (by decide)]; decide

example : ¬ 720 ∣ 180 * Boundary.bipyramid.card :=
  Boundary.bipyramid_counterexample.2.2.2.2

example : ¬ ∃ n : ℕ, tv v w z Lattice.half = n := Lattice.sharp_quarter.2.2

example (m t : ℕ) (hm : 0 < m) (ht : t < FCC.depth m) : ¬ FCC.Separates m t :=
  FCC.lower_bound hm ht

example : FCC.Sharp 2 := FCC.sharp_2

example : FCC.Separates 2 3 := FCC.sharp_2.1

example : {p | FCC.Inside 2 p}.ncard = 201 := FCC.cardinal201

example : FCC.walks 2 3 (2,2,2) ≠ FCC.walks 2 3 (3,2,1) := by
  intro he
  have hk := FCC.sharp_2.1 (2,2,2) (3,2,1) (by decide) (by decide) he
  exact (by decide : FCC.key (2,2,2) ≠ FCC.key (3,2,1)) hk

example : FCC.Conjecture ↔ ∀ m, 0 < m → FCC.CrossingSeparated m (FCC.depth m) :=
  FCC.conjecture_iff_crossing

example : ((FCC.reps 2).flatMap fun p =>
    (FCC.reps 2).filter fun q => decide (FCC.Crossing p q)).length = 5 := by
  decide +kernel

example {p q : FCC.Point} (hp : FCC.Inside 2 p) (hq : FCC.Inside 2 q) :
    FCC.walks 2 3 p = FCC.walks 2 3 q ↔ FCC.SameOrbit 2 p q :=
  FCC.count_iff_orbit FCC.sharp_2.1 hp hq

-- The optimal all-scale threshold and its consequences.
example {m : Nat} (hm : 0 < m) (t : Nat) :
    FCC.HistorySeparates m t ↔ FCC.depth m ≤ t :=
  FCC.history_sharp hm t

example {m : Nat} (hm : 0 < m) {p q : FCC.Point}
    (hp : FCC.Inside m p) (hq : FCC.Inside m q) :
    (∀ i ≤ FCC.depth m, FCC.walks m i p = FCC.walks m i q) ↔ FCC.SameOrbit m p q :=
  FCC.history_iff_orbit hm hp hq

example {m : Nat} (hm : 0 < m) (t : Nat) :
    Vacancy.Detects m t ↔ FCC.depth m ≤ t :=
  Vacancy.deletion_threshold hm t

example {m : Nat} (hm : 0 < m) {p q : FCC.Point}
    (hp : FCC.Inside m p) (hq : FCC.Inside m q) :
    (Vacancy.crystal m).CardsIso p q ↔
      ∀ t ≤ FCC.depth m, Vacancy.deleted m p t = Vacancy.deleted m q t :=
  Vacancy.cards_iff_totals hm hp hq

example {p q : FCC.Point} (hp : FCC.Inside 2 p) (hq : FCC.Inside 2 q) :
    Vacancy.deleted 2 p 3 = Vacancy.deleted 2 q 3 ↔ FCC.key p = FCC.key q :=
  Vacancy.single_201 hp hq

example {m : Nat} (hm : 0 < m) :
    FCC.Weighted.Classifies m (FCC.depth m) (13^(FCC.depth m)+1 : Nat) :=
  FCC.Weighted.explicit_weight hm

example {m : Nat} (hm : 0 < m) (t : Nat) :
    (∀ p q, FCC.Inside m p → FCC.Inside m q →
      (FCC.Refinement.paint m t p = FCC.Refinement.paint m t q ↔ FCC.SameOrbit m p q)) ↔
        FCC.depth m ≤ t :=
  FCC.Refinement.sharp hm t

example {m n : Nat} (hm : 0 < m) (hn : n < 4*m) :
    ¬ Vacancy.PairDetects m n :=
  Vacancy.pair_lower_bound hm hn

example {m : Nat} (hm : 0 < m) :
    Vacancy.deletedPair m (Vacancy.east m) (Vacancy.opposite m) (4*m) <
    Vacancy.deletedPair m (Vacancy.east m) (Vacancy.west m) (4*m) :=
  Vacancy.pair_split hm
