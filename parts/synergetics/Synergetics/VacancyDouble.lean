
import Synergetics.VacancyDistance
import Synergetics.VacancyReflection
import Synergetics.VacancyPair
import Synergetics.VacancyPairIso

/-!
# A lower bound for two missing sites

One vacancy is fixed on the eastern face. On the opposite face compare
two reflected choices for the second vacancy. A walk shorter than 4m
cannot have visited both deleted sites. At exactly 4m a strict difference
comes from the number of walks between the sites.
-/

set_option autoImplicit false
namespace Synergetics.Vacancy
open Synergetics.FCC

def deletedPair (m : Nat) (a b : FCC.Point) (t : Nat) : Nat :=
  (crystal m).pairRemaining a b t

def PairDetects (m n : Nat) : Prop :=
  ∀ a b c d, Inside m a → Inside m b → Inside m c → Inside m d →
    a ≠ b → c ≠ d → (∀ i ≤ n, deletedPair m a b i = deletedPair m c d i) →
    PairOrbit m a b c d

variable {m n : Nat}

private theorem ne_west (hm : 0 < m) : east m ≠ west m := by
  simp only [east,west,ne_eq,Prod.mk.injEq]
  omega

private theorem ne_opposite (hm : 0 < m) : east m ≠ opposite m := by
  simp only [east,opposite,ne_eq,Prod.mk.injEq]
  omega

private theorem west_zero (ht : n < 4*m) :
    (crystal m).hit (west m) n (east m) = 0 := by
  apply hit_far
  simp only [east,west]
  omega

private theorem opposite_zero (ht : n < 4*m) :
    (crystal m).hit (opposite m) n (east m) = 0 := by
  apply hit_far
  simp only [east,opposite]
  omega

theorem pair_difference (hm : 0 < m) (hn : n ≤ 4*m) :
    deletedPair m (east m) (west m) n + 2*(crystal m).hit (opposite m) n (east m) =
    deletedPair m (east m) (opposite m) n + 2*(crystal m).hit (west m) n (east m) := by
  have a := (mem_crystal ..).mpr (east_inside m)
  have b := (mem_crystal ..).mpr (west_inside m)
  have c := (mem_crystal ..).mpr (opposite_inside m)
  have h₁ := (crystal m).pair_twice a b (ne_west hm) n (fun i hi => west_zero (by omega))
  have h₂ := (crystal m).pair_twice a c (ne_opposite hm) n (fun i hi => opposite_zero (by omega))
  have keyEq : key (west m) = key (opposite m) := by
    simp only [key,west,opposite,peak,low,mass,Int.natAbs_neg]
  have e := deleted_invariant (west_inside m) (opposite_inside m) (sameOrbit_of_key m keyEq) n
  unfold deleted at e
  unfold deletedPair
  omega

theorem pair_tie (hm : 0 < m) (hn : n < 4*m) :
    deletedPair m (east m) (west m) n = deletedPair m (east m) (opposite m) n := by
  have h := pair_difference hm (Nat.le_of_lt hn)
  rw [west_zero hn,opposite_zero hn] at h
  omega

theorem pair_split (hm : 0 < m) :
    deletedPair m (east m) (opposite m) (4*m) < deletedPair m (east m) (west m) (4*m) := by
  have h := pair_difference hm (Nat.le_refl _)
  have g := reflected_gap hm
  omega

/-- The two pairs are intrinsically distinct in the parent graph. -/
theorem different_pairs (hm : 0 < m) :
    ¬ PairOrbit m (east m) (west m) (east m) (opposite m) := by
  intro same
  have eq := same.hit (east_inside m) (west_inside m) (4*m)
  have a := (mem_crystal ..).mpr (east_inside m)
  have b := (mem_crystal ..).mpr (west_inside m)
  have c := (mem_crystal ..).mpr (opposite_inside m)
  rw [← (crystal m).hit_symm a b, ← (crystal m).hit_symm a c] at eq
  have g := reflected_gap hm
  omega

/-- Even the surviving graphs are nonisomorphic. -/
theorem pair_cards_differ (hm : 0 < m) :
    ¬ (crystal m).PairCardsIso (east m) (west m) (east m) (opposite m) := by
  intro iso
  have eq := (crystal m).pair_card_totals iso (4*m)
  exact (Nat.ne_of_lt (pair_split hm)) eq.symm

/-- A necessary depth for all unordered pairs of distinct deleted sites.
The example attains its first separation there. No general upper bound
for all pairs is asserted. -/
theorem pair_lower_bound (hm : 0 < m) (hn : n < 4*m) : ¬ PairDetects m n := by
  intro test
  exact different_pairs hm (test _ _ _ _ (east_inside m) (west_inside m)
    (east_inside m) (opposite_inside m) (ne_west hm) (ne_opposite hm)
    (fun _ hi => pair_tie hm (Nat.lt_of_le_of_lt hi hn)))

end Synergetics.Vacancy
