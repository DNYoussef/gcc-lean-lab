import Synergetics.ParentGroup
import Synergetics.ScalarInterior

/-!
# Recognizing ordered pairs by a single count on an intact crystal
For unordered pairs, take the larger count from the two possible orders.
This is a coordinate-aware alternative to the total after deleting two sites.
The low balanced digit is a coordinate of p, the high digit a coordinate of q.
One signed permutation acts on both digits. The image is sufficiently central
that the interior single-count theorem applies without a conjecture.

In `digit_injective` the low coordinate ranges from minus
twice the scale to twice the scale. The radix is one more
than this interval's width. A nonzero change in the high
coordinate cannot be canceled by changing the low one.
For the centered digits of an odd base see [Neidmann2022], p. 11.
Here we only need two digits with bounded low coordinate.
The divisor bound at [MathlibInt2026], line 105, also suffices.

The crucial point for `ordered` is that signs and coordinate
permutations act on both sites together. The encoded point is
in the central cube of the target crystal. At input scale zero
the target scale is zero. At positive scale the target is larger
and `unordered_iff_orbit` permits exchanging the two sites.
Its count can be computed from their coordinates. It gives
no reconstruction from deletion totals in the smaller graph.

References
[Neidmann2022] Dana Neidmann.
Directed Graphs from Exact Covering Systems.
Journal of Integer Sequences 25, Article 22.2.4, 2022.

[MathlibInt2026] The mathlib community.
Mathlib, Data/Int/Basic.lean.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Probe
open FCC Coxeter
variable {m : ℕ} {p q r t : FCC.Point}

/-- Represent two signed coordinates by one integer in base four times the scale plus one. -/
def digit (m : ℕ) (x y : ℤ) := x + (4*(m:ℤ)+1)*y
/-- Apply the two-coordinate encoding independently in all three directions. -/
def lift (m : ℕ) (p q : FCC.Point) : FCC.Point :=
  (digit m p.1 q.1, digit m p.2.1 q.2.1, digit m p.2.2 q.2.2)
/-- Choose an enlarged even scale whose central cube contains all encoded pairs. -/
def scale (m : ℕ) := 4 * (m + (4*m+1)*m)

/-- Bounded low coordinates recover both entries uniquely, even with unrestricted high coordinates. -/
theorem digit_injective {x y u v : ℤ} (hx : x.natAbs ≤ 2*m) (hu : u.natAbs ≤ 2*m)
    (e : digit m x y = digit m u v) : x = u ∧ y = v := by
  unfold digit at e
  have pos : 0 < 4*(m:ℤ)+1 := by omega
  -- If the high coordinates differ, even a one-unit gap exceeds the whole low-coordinate range after
  -- scaling.
  rcases lt_trichotomy y v with l|l|l
  · have w := mul_le_mul_of_nonneg_left (show y+1 ≤ v by omega) pos.le
    rw [mul_add,mul_one] at w
    omega
  · subst v; omega
  · have w := mul_le_mul_of_nonneg_left (show v+1 ≤ y by omega) pos.le
    rw [mul_add,mul_one] at w
    omega

/-- Recover both sites from their encoding when the two possible low sites are inside. -/
theorem injective (hp : Inside m p) (hr : Inside m r)
    (eq : lift m p q = lift m r t) : p = r ∧ q = t := by
  simp only [Inside,peak,Nat.max_le,lift,Prod.mk.injEq] at hp hr eq
  obtain ⟨x,a⟩ := digit_injective hp.1.1 hr.1.1 eq.1
  obtain ⟨y,b⟩ := digit_injective hp.1.2.1 hr.1.2.1 eq.2.1
  obtain ⟨z,c⟩ := digit_injective hp.1.2.2 hr.1.2.2 eq.2.2
  exact ⟨Prod.ext x (Prod.ext y z),Prod.ext a (Prod.ext b c)⟩

/-- When both coordinates meet the parent bound, the encoding fits within half the enlarged scale. -/
theorem digit_bound {x y : ℤ} (hx : x.natAbs ≤ 2*m) (hy : y.natAbs ≤ 2*m) :
    2 * (digit m x y).natAbs ≤ scale m := by
  have u := Int.natAbs_add_le x ((4*(m:ℤ)+1)*y)
  rw [Int.natAbs_mul,show (4*(m:ℤ)+1).natAbs=4*m+1 by omega] at u
  have v := Nat.mul_le_mul_left (4*m+1) hy
  rw [show (4*m+1)*(2*m)=2*((4*m+1)*m) by ring] at v
  unfold scale digit
  omega

/-- Coordinate bounds and parity put the encoded point in the central cube of the target crystal. -/
theorem central (hp : Inside m p) (hq : Inside m q) :
    Inside (scale m) (lift m p q) ∧ InCube (scale m) (lift m p q) := by
  simp only [Inside,peak,Nat.max_le,mass] at hp hq
  have u := digit_bound hp.1.1 hq.1.1
  have v := digit_bound hp.1.2.1 hq.1.2.1
  have w := digit_bound hp.1.2.2 hq.1.2.2
  -- An odd radix adds the parities. The two original sites have equal parity, giving the required even
  -- parity.
  have even : scale m % 2 = 0 := by unfold scale; omega
  have par (x y : ℤ) : (digit m x y).natAbs % 2 = (x.natAbs+y.natAbs)%2 := by
    rw [show digit m x y = x+y+4*((m:ℤ)*y) by unfold digit; ring]
    omega
  have a := par p.1 q.1
  have b := par p.2.1 q.2.1
  have c := par p.2.2 q.2.2
  simp only [Inside,InCube,peak,Nat.max_le,mass,lift,depth]
  omega

/-- Reading any coordinate after lifting gives the corresponding pair of encoded entries. -/
theorem coord (m : ℕ) (p q : FCC.Point) (i : Fin 3) :
    site (lift m p q) i = digit m (site p i) (site q i) := by
  fin_cases i <;> rfl

/-- Encoding commutes with the simultaneous action of each signed permutation. -/
theorem equivariant (m : ℕ) (s : Signed) (p q : FCC.Point) :
    operate s (lift m p q) = lift m (operate s p) (operate s q) := by
  apply site_injective
  funext i
  rw [site_operate,coord,site_operate,site_operate]
  simp only [act,coord,digit]
  split <;> ring

/-- Count terminal walks at the encoded point in the enlarged intact crystal. -/
def value (m : ℕ) (p q : FCC.Point) := walks (scale m) (depth (scale m)) (lift m p q)

/-- Two values agree exactly when one signed permutation sends each ordered endpoint to its partner. -/
theorem ordered (hp : Inside m p) (hq : Inside m q) (hr : Inside m r) (ht : Inside m t) :
    value m p q = value m r t ↔ ∃ s, operate s p = r ∧ operate s q = t := by
  obtain ⟨a,b⟩ := central hp hq
  obtain ⟨c,d⟩ := central hr ht
  unfold value
  -- Inside the central cube the terminal count determines the key. Decode after applying the common
  -- symmetry.
  rw [terminal_cube_iff_key a c b d,key_iff_signed]
  constructor
  · rintro ⟨s,h⟩
    rw [← site_operate,equivariant] at h
    exact ⟨s,injective ((inside_operate ..).mpr hp) hr (site_injective h)⟩
  · rintro ⟨s,rfl,rfl⟩
    exact ⟨s,by rw [← site_operate,equivariant]⟩

/-- Retain the larger of the two ordered counts. -/
def unordered (m : ℕ) (p q : FCC.Point) := max (value m p q) (value m q p)

/-- For positive scale the retained count classifies pairs up to a common graph symmetry and
interchange. -/
theorem unordered_iff_orbit (hm : 0 < m) (hp : Inside m p) (hq : Inside m q)
    (hr : Inside m r) (ht : Inside m t) :
    unordered m p q = unordered m r t ↔ PairOrbit m p q r t := by
  rw [pair_iff_signed hm hp hq]
  unfold unordered
  constructor
  · intro h
    -- Select an order attaining each maximum, then align endpoints in those two orders.
    rcases le_total (value m p q) (value m q p) with a|a <;>
      rcases le_total (value m r t) (value m t r) with b|b
    · obtain ⟨s,u,v⟩ := (ordered hq hp ht hr).mp ((max_eq_right a).symm.trans (h.trans (max_eq_right b)))
      exact ⟨s,.inl ⟨v,u⟩⟩
    · obtain ⟨s,u,v⟩ := (ordered hq hp hr ht).mp ((max_eq_right a).symm.trans (h.trans (max_eq_left b)))
      exact ⟨s,.inr ⟨v,u⟩⟩
    · obtain ⟨s,u,v⟩ := (ordered hp hq ht hr).mp ((max_eq_left a).symm.trans (h.trans (max_eq_right b)))
      exact ⟨s,.inr ⟨u,v⟩⟩
    · obtain ⟨s,u,v⟩ := (ordered hp hq hr ht).mp ((max_eq_left a).symm.trans (h.trans (max_eq_left b)))
      exact ⟨s,.inl ⟨u,v⟩⟩
  · rintro ⟨s,⟨a,b⟩|⟨a,b⟩⟩
    · rw [(ordered hp hq hr ht).mpr ⟨s,a,b⟩,(ordered hq hp ht hr).mpr ⟨s,b,a⟩]
    · rw [(ordered hp hq ht hr).mpr ⟨s,a,b⟩,(ordered hq hp hr ht).mpr ⟨s,b,a⟩,max_comm]

end Synergetics.Vacancy.Probe
