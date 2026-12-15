import Synergetics.ScalarGap
import Synergetics.ScalarFaces
import Synergetics.WalkCollision

/-!
# An all-scale region of strict separation for the terminal unweighted count

For descending nonnegative coordinates compare (total, total − 2·smallest,
total − 2·middle) lexicographically. If the lower triple lies in the
interior cube, its final count strictly exceeds that of the higher triple.
Only one point is required to be in the cube. In particular the theorem
handles incomparable majorization pairs in the interior at every scale.
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar

variable {m n : ℕ} {a b c h x y z g : ℤ}

/-- A ratio bound at the last possible slack just below a given one. -/
theorem ratio_below {k : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (lt : h < g) (gn : g ≤ n)
    (hr : (k+1)*((n:ℤ)-g) ≤ 2*(n:ℤ)+1) : k * loss n g < loss n h := by
  have r := loss_ratio (n := n) (h := g-1) (by omega) (by omega) hk
    (by rw [show (n:ℤ)-(g-1)-1 = (n:ℤ)-g by omega]; exact hr)
  rw [sub_add_cancel] at r
  exact lt_of_lt_of_le r (loss_le n (by omega : h ≤ g-1))

theorem heavier (sa : Shape m a b c h) (sb : Shape m x y z g) (hn : n = depth m)
    (inner : x + n ≤ 2*(m:ℤ)) (lt : h < g) :
    walks m n (a,b,c) < walks m n (x,y,z) := by
  have r := shape_range sb hn inner
  have l := lower_H sa hn
  have u := upper_H sb hn inner
  unfold Shape at sa sb
  by_cases far : 5*((n:ℤ)-g) ≤ 2*(n:ℤ)+1
  · have d := ratio_below (k := 4) (n := n) (by decide) sa.2.2.2.2.1 lt (by omega)
      (by omega)
    have t := loss_le (h := g) (j := g+z) n (by omega)
    omega
  · have d := ratio_below (k := 2) (n := n) (by decide) sa.2.2.2.2.1 lt (by omega)
      (by omega)
    have t := ratio_below (n := n) (h := g) (g := g+z) (k := 3) (by decide)
      (by omega) (by omega) (by omega) (by omega)
    omega

theorem earlier_second (sa : Shape m a b c h) (sb : Shape m x y z h) (hn : n = depth m)
    (inner : x + n ≤ 2*(m:ℤ)) (lt : c < z) :
    walks m n (a,b,c) < walks m n (x,y,z) := by
  have r := shape_range sb hn inner
  have l := lower_J sa hn r.1
  have u := upper_J sb hn inner
  unfold Shape at sa sb
  have d := ratio_below (n := n) (h := h+c) (g := h+z) (k := 5) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  have t := loss_nonneg n (h+z)
  omega

theorem earlier_third (sa : Shape m a b c h) (sb : Shape m x y c h) (hn : n = depth m)
    (inner : x + n ≤ 2*(m:ℤ)) (lt : b < y) :
    walks m n (a,b,c) < walks m n (x,y,c) := by
  have r := shape_range sb hn inner
  have l := lower_K sa hn r.1
  have u := upper_K sb hn inner
  unfold Shape at sa sb
  have d := ratio_below (n := n) (h := h+b) (g := h+y) (k := 3) (by decide)
      (by omega) (by omega) (by omega) (by omega)
  omega

end Synergetics.FCC.History.Scalar

namespace Synergetics.FCC
open History History.Scalar

/-- The coordinate walls cannot be crossed by the target round. -/
def InCube (m : ℕ) (p : Point) : Prop := peak p + depth m ≤ 2*m

theorem inCube_iff (m : ℕ) (p : Point) :
    InCube m p ↔ peak p ≤ (m+m%2)/2 := by
  unfold InCube depth
  omega

/-- Lexicographic order on the three leading diagonal heights, in
descending absolute coordinates. A smaller total wins. At equal total
the larger smallest coordinate wins, then the larger middle one. -/
def DiagonalBefore (p q : Key) : Prop :=
  let P := p.1+p.2.1+p.2.2
  let Q := q.1+q.2.1+q.2.2
  P < Q ∨ (P = Q ∧ (q.2.2 < p.2.2 ∨ (q.2.2 = p.2.2 ∧ q.2.1 < p.2.1)))

variable {m : ℕ} {p q : Point} {u v : Key}

theorem shapes (h : Canonical m u) :
    ∃ g, Shape m u.1 u.2.1 u.2.2 g := by
  refine ⟨(3*(m:ℤ)-u.1-u.2.1-u.2.2)/2,?_⟩
  simp only [Shape,Canonical] at *
  omega

theorem diagonal_total (ne : u ≠ v) : DiagonalBefore u v ∨ DiagonalBefore v u := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨x,y,z⟩ := v
  simp only [DiagonalBefore,ne_eq,Prod.mk.injEq] at *
  omega

theorem quotient_diagonal_strict (hu : Canonical m u) (hv : Canonical m v)
    (interior : u.1 + depth m ≤ 2*m) (d : DiagonalBefore u v) :
    quotient m (depth m) v < quotient m (depth m) u := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨x,y,z⟩ := v
  obtain ⟨g,sb⟩ := shapes hu
  obtain ⟨h,sa⟩ := shapes hv
  rw [quotient_on_key hu,quotient_on_key hv]
  simp only [point,DiagonalBefore] at d interior sa sb ⊢
  have inner : (a:ℤ) + depth m ≤ 2*(m:ℤ) := by omega
  rcases d with dm|⟨dm,d⟩
  · exact heavier sa sb rfl inner (by unfold Shape at sa sb; omega)
  have e : g = h := by unfold Shape at sa sb; omega
  subst g
  rcases d with l|⟨rfl,l⟩
  · exact earlier_second sa sb rfl inner (by omega)
  · exact earlier_third sa sb rfl inner (by omega)

/-- Only the first site is assumed to lie in the cube. -/
theorem walks_diagonal_strict (hp : Inside m p) (hq : Inside m q) (inner : InCube m p)
    (d : DiagonalBefore (key p) (key q)) :
    walks m (depth m) q < walks m (depth m) p := by
  rw [← quotient_correct,← quotient_correct m (depth m) p]
  exact quotient_diagonal_strict ((key_valid ..).mpr hp) ((key_valid ..).mpr hq) inner d

theorem terminal_cube_iff_key (hp : Inside m p) (hq : Inside m q) (ip : InCube m p)
    (iq : InCube m q) : walks m (depth m) p = walks m (depth m) q ↔ key p = key q := by
  refine ⟨fun e => ?_,orbit_invariant m _⟩
  by_contra ne
  rcases diagonal_total ne with d|d
  · exact (Nat.ne_of_lt (walks_diagonal_strict hp hq ip d)) e.symm
  · exact (Nat.ne_of_lt (walks_diagonal_strict hq hp iq d)) e

theorem terminal_cube_iff_orbit (hm : 0 < m) (hp : Inside m p) (hq : Inside m q)
    (ip : InCube m p) (iq : InCube m q) :
    walks m (depth m) p = walks m (depth m) q ↔ SameOrbit m p q :=
  (terminal_cube_iff_key hp hq ip iq).trans (orbit_iff_key_all hm hp hq).symm

/-- A residual obligation, ordered by diagonal height. Only the site
that has the *smaller* diagonal triple must escape the interior cube. -/
def OuterCrossing (m : ℕ) (u v : Key) : Prop :=
  DiagonalBefore u v ∧ 2*m < u.1+depth m ∧ ¬PrefixLE u v ∧ ¬PrefixLE v u

theorem sharp_iff_outer (hm : 0 < m) : Sharp m ↔
    ∀ u v : Key, Canonical m u → Canonical m v → OuterCrossing m u v →
      quotient m (depth m) u ≠ quotient m (depth m) v := by
  rw [sharp_iff_crossing hm]
  have dir {x y : Key} (hx : Canonical m x) (hy : Canonical m y)
      (nxy : ¬PrefixLE x y) (nyx : ¬PrefixLE y x) (d : DiagonalBefore x y)
      (eq : quotient m (depth m) x = quotient m (depth m) y) :
      OuterCrossing m x y := by
    refine ⟨d,?_,nxy,nyx⟩
    by_contra! bad
    exact (Nat.ne_of_lt (quotient_diagonal_strict hx hy bad d)) eq.symm
  constructor
  · intro all x y hx hy r e
    rcases crossing_or_reverse r.2.2.1 r.2.2.2 with c|c
    · exact all x y hx hy c e
    · exact all y x hy hx c e.symm
  · intro all x y hx hy c e
    have ne : x ≠ y := by
      rintro rfl
      exact c.2.1 ⟨le_rfl,le_rfl,le_rfl⟩
    rcases diagonal_total ne with d|d
    · exact all x y hx hy (dir hx hy c.2.1 c.2.2 d e) e
    · exact all y x hy hx (dir hy hx c.2.2 c.2.1 d e.symm) e.symm

end Synergetics.FCC
