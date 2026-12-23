import Synergetics.WalkBalance
import Synergetics.WalkAxis

/-!
# Weak majorization and the scalar walk count

For positive size and at or after the stated depth, distinct sorted triples
of absolute coordinates ordered by weak majorization have strictly different
counts. The triple with larger prefix sums has fewer walks. The proof moves
a unit toward a deficit or removes two surplus units. Intermediate triples
need not be sorted.

For two decreasing triples, the three inequalities in
`majorization_strict` compare the first entry, the first two entries
together and the whole sum. This is weak majorization as in
[Niezgoda2013], Definition 2.1. In the theorem only the target of the
moves must be sorted. The prefix sums of the other triple are tested in
the displayed order. Both starts must be nonnegative and inside.

At positive size and from the stated depth onward, an inward
transfer or removal of two surplus units increases the walk count.
In `descend` the weights three, two and one on consecutive coordinates
give a decreasing integer at every step. Among triples satisfying
the stated prefix comparisons, equality forces identical triples.

References
[Niezgoda2013] Marek Niezgoda.
A review of selected topics in majorization theory.
Banach Center Publications 99, 2013. doi:10.4064/bc99-0-9
-/
set_option autoImplicit false
namespace Synergetics.FCC

variable {m t : Nat} {a b c x y z u v w : Int}

/-- If the first site is allowed, the second is allowed and has strictly more walks. -/
private def Advance (m t : Nat) (x y z u v w : Int) : Prop :=
  Inside m (x,y,z) →
    Inside m (u,v,w) ∧ walks m t (x,y,z) < walks m t (u,v,w)

/-- Exchanging the first two coordinates preserves the solid. -/
private theorem inner_xy : Inside m (x,y,z) ↔ Inside m (y,x,z) := by
  simp only [Inside,peak,mass,Nat.max_le]
  omega

/-- Exchanging the last two coordinates preserves the solid. -/
private theorem inner_yz : Inside m (x,y,z) ↔ Inside m (x,z,y) := by
  simp only [Inside,peak,mass,Nat.max_le]
  omega

/-- Exchange the first two coordinates at both ends of a strict comparison. -/
private theorem Advance.xy (h : Advance m t x y z u v w) :
    Advance m t y x z v u w := by
  intro hi
  obtain ⟨hm,hw⟩ := h (inner_xy.mpr hi)
  exact ⟨inner_xy.mp hm, by rw [walks_xy m t x y, walks_xy m t u v]; exact hw⟩

/-- Exchange the last two coordinates at both ends of a strict comparison. -/
private theorem Advance.yz (h : Advance m t x y z u v w) :
    Advance m t x z y u w v := by
  intro hi
  obtain ⟨hm,hw⟩ := h (inner_yz.mpr hi)
  exact ⟨inner_yz.mp hm, by rw [walks_yz m t x y z, walks_yz m t u v w]; exact hw⟩

/-- Transfer one unit across a gap of at least two to increase the walk count. -/
private theorem toward (hm : 0 < m) (ht : depth m ≤ t) (h : y+2 ≤ x) (z : Int) :
    Advance m t x y z (x-1) (y+1) z := by
  intro hi
  have hj : Inside m (x-1,y+1,z) := by
    simp only [Inside,peak,mass,Nat.max_le] at hi ⊢
    omega
  have r := Balance.transfer_strict hm ht hj (by omega)
  rw [show x-1+1=x by omega, show y+1-1=y by omega] at r
  exact ⟨hj,r⟩

/-- Reflecting the second coordinate leaves every walk count unchanged. -/
private theorem neg₂ (m t : Nat) (x y z : Int) :
    walks m t (x,-y,z) = walks m t (x,y,z) := by
  rw [walks_xy m t (-y) x, walks_neg, walks_xy m t x y]

/-- When the first two coordinates sum to at least two, decreasing both by one improves the count. -/
private theorem remove_pair (hm : 0 < m) (ht : depth m ≤ t)
    (h : 2 ≤ x+y) (z : Int) : Advance m t x y z (x-1) (y-1) z := by
  intro hi
  -- Reflect one coordinate to turn a simultaneous decrease into a transfer.
  have hn : Inside m (x,-y,z) := by
    simpa only [Inside,peak,mass,Int.natAbs_neg] using hi
  obtain ⟨hj,r⟩ := toward hm ht (by omega : -y+2 ≤ x) z hn
  rw [show -y+1= -(y-1) by omega] at hj r
  rw [neg₂,neg₂] at r
  exact ⟨by simpa only [Inside,peak,mass,Int.natAbs_neg] using hj,r⟩

/-- Remove two units from the first coordinate while leaving the other two nonnegative. -/
private theorem remove_two (ht : depth m ≤ t)
    (hx : 2 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Advance m t x y z (x-2) y z := by
  intro hi
  have hj : Inside m (x-2,y,z) := by
    simp only [Inside,peak,mass,Nat.max_le] at hi ⊢
    omega
  refine ⟨hj,?_⟩
  -- Sort only the two untouched coordinates for the axis comparison.
  by_cases h : z ≤ y
  · exact axis_strict hi hj (by omega) (by omega) hz h ht
  rw [walks_yz m t x z y, walks_yz m t (x-2) z y]
  exact axis_strict (inner_yz.mp hi) (inner_yz.mp hj) (by omega) (by omega) hy (by omega) ht

/-- A chain of improving moves reaches the sorted target within a bound on the weighted coordinate sum.
-/
private theorem descend (hm : 0 < m) (ht : depth m ≤ t)
    (ha : 0 ≤ c) (hb : c ≤ b) (hc : b ≤ a)
    (hA : Inside m (a,b,c))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hi : Inside m (x,y,z)) (h1 : a ≤ x)
    (h2 : a+b ≤ x+y) (h3 : a+b+c ≤ x+y+z)
    (N : Nat) (bound : 3*x+2*y+z < (N:Int)) :
    walks m t (x,y,z) ≤ walks m t (a,b,c) ∧
    (walks m t (x,y,z) = walks m t (a,b,c) → x=a ∧ y=b ∧ z=c) := by
  -- Induct on a strict bound for three times the first coordinate plus twice the second plus the
  -- third.
  induction N generalizing x y z with
  | zero => omega
  | succ N ih =>
    -- A strict first step and a weak comparison for the remainder give a strict comparison overall.
    have go (u v w : Int) (step : Advance m t x y z u v w)
        (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
        (e1 : a ≤ u) (e2 : a+b ≤ u+v) (e3 : a+b+c ≤ u+v+w)
        (lt : 3*u+2*v+w < 3*x+2*y+z) :
        walks m t (x,y,z) ≤ walks m t (a,b,c) ∧
        (walks m t (x,y,z) = walks m t (a,b,c) → x=a ∧ y=b ∧ z=c) := by
      obtain ⟨hj,smaller⟩ := step hi
      have hh := (ih hu hv hw hj e1 e2 e3 (by omega)).1
      omega
    -- Fix deficits from left to right. A donor and recipient differ by at least two.
    by_cases h : y < b
    · apply go _ _ _ (toward hm ht (show y+2 ≤ x by omega) z) <;> omega
    by_cases k : z < c
    · by_cases j : b < y
      · apply go _ _ _ (toward hm ht (show z+2 ≤ y by omega) x).yz.xy <;> omega
      · apply go _ _ _ (toward hm ht (show z+2 ≤ x by omega) y).yz <;> omega
    -- All coordinates now meet their targets. Remove any two surplus units.
    by_cases l : a+2 ≤ x
    · apply go _ _ _ (remove_two ht (show 2 ≤ x by omega) hy hz) <;> omega
    by_cases n : b+2 ≤ y
    · apply go _ _ _ (remove_two ht (show 2 ≤ y by omega) hx hz).xy <;> omega
    by_cases p : c+2 ≤ z
    · apply go _ _ _ (remove_two ht (show 2 ≤ z by omega) hx hy).xy.yz <;> omega
    -- Once all surpluses are at most one, equal parity forces either two surpluses or none.
    have parity : (x+y+z)%2 = (a+b+c)%2 := by
      simp only [Inside,mass] at hA hi
      omega
    by_cases r : a < x
    · by_cases s : b < y
      · apply go _ _ _ (remove_pair hm ht (show 2 ≤ x+y by omega) z) <;> omega
      · apply go _ _ _ (remove_pair hm ht (show 2 ≤ x+z by omega) y).yz <;> omega
    by_cases s : b < y
    · apply go _ _ _ (remove_pair hm ht (show 2 ≤ y+z by omega) x).yz.xy <;> omega
    -- With no remaining surplus the two triples agree coordinate by coordinate.
    have ex : x=a := by omega
    have ey : y=b := by omega
    have ez : z=c := by omega
    rw [ex,ey,ez]
    exact ⟨Nat.le_refl _,fun _ => ⟨rfl,rfl,rfl⟩⟩

/-- At or beyond the stated depth, a distinct triple whose prefix sums in the given
order dominate those of the decreasing target has strictly fewer walks. -/
theorem majorization_strict (hm : 0 < m) (ht : depth m ≤ t)
    (ha : 0 ≤ c) (hb : c ≤ b) (hc : b ≤ a) (hA : Inside m (a,b,c))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hi : Inside m (x,y,z)) (h1 : a ≤ x)
    (h2 : a+b ≤ x+y) (h3 : a+b+c ≤ x+y+z)
    (hne : (x,y,z) ≠ (a,b,c)) :
    walks m t (x,y,z) < walks m t (a,b,c) := by
  obtain ⟨le,eq⟩ := descend hm ht ha hb hc hA hx hy hz hi h1 h2 h3
    ((3*x + 2*y + z).toNat + 1) (by omega)
  apply Nat.lt_of_le_of_ne le
  intro h
  exact hne (by simpa only [Prod.mk.injEq] using eq h)

end Synergetics.FCC
