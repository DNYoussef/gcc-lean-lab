import Synergetics.ScalarSquare

/-!
# Strict terminal order extends past the onset of square exits

For n = depth m ≥ 300, it suffices that the point with the smaller
lexicographic diagonal triple have peak at most 2n/5. The coordinate
walls can now remove words from the count. We pay for all three walls
out of the strict margin in the diagonal comparison.

A site's total number of walks of each length is the first
invariant on p. 3 of [FuhlbruckEtAl2024]. Their Lemma 2.4
and Figure 1(a) illustrate why such counts can miss graph
orbits in general.

In this crystal take depth at least 300. If both sites have
largest coordinate magnitude at most two fifths of the depth,
`terminal_wide_iff_orbit` uses just the count at that depth.
For arbitrary sites `short_history_iff_orbit` adds the counts
at each length for which five times that length is at
most four times the depth plus seven. Terminal separation outside the wide
cube remains a separate condition in `sharp_iff_far`.

References
[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar

variable {m n : ℕ} {a b c h x y z g : ℤ}

/-- Locate the three relevant diagonal levels using the two-fifths bound on the first coordinate. -/
private theorem wide_shape (sb : Shape m x y z g) (hn : n = depth m)
    (wide : 5*x ≤ 2*(n:ℤ)) :
    2*(n:ℤ) ≤ 5*g ∧ 3*(n:ℤ) ≤ 5*(g+z) ∧ 4*(n:ℤ) ≤ 5*(g+y) ∧ g+y ≤ n := by
  simp only [Shape,depth] at *
  omega

/-- Bound the combined diagonal losses strictly below twenty-five twenty-eighths of the earlier loss. -/
private theorem margin (sb : Shape m x y z g) (hn : n = depth m)
    (large : 300 ≤ n) (wide : 5*x ≤ 2*(n:ℤ)) :
    28*(loss n g + loss n (g+z) + 2*loss n (g+y)) < 25*loss n (g-1) := by
  have w := wide_shape sb hn wide
  unfold Shape at sb
  have a := loss_le (h := g) (j := g+z) n (by omega)
  have b := loss_le (h := g) (j := g+y) n (by omega)
  have l := loss_nonneg n g
  -- Separate the ranges where a ratio bound on the first loss suffices from those needing the other
  -- two levels.
  by_cases high : 2*(n:ℤ) ≤ 3*g
  · have d := ratio_below (k := 5) (n := n) (h := g-1) (g := g)
      (by decide) (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases mid : 3*(n:ℤ) ≤ 5*g
  · have d := ratio_below (k := 4) (n := n) (h := g-1) (g := g)
      (by decide) (by omega) (by omega) (by omega) (by omega)
    have t := ratio_below (k := 2) (n := n) (h := g) (g := g+y)
      (by decide) (by omega) (by omega) (by omega) (by omega)
    omega
  · have d := ratio_below (k := 2) (n := n) (h := g-1) (g := g)
      (by decide) (by omega) (by omega) (by omega) (by omega)
    have t := ratio_below (k := 4) (n := n) (h := g) (g := g+z)
      (by decide) (by omega) (by omega) (by omega) (by omega)
    have r := ratio_below (k := 8) (n := n) (h := g) (g := g+y)
      (by decide) (by omega) (by omega) (by omega) (by omega)
    omega

/-- A larger first clearance gives more walks when the site with that clearance is in the wide cube. -/
theorem wide_heavier (sa : Shape m a b c h) (sb : Shape m x y z g)
    (hn : n = depth m) (large : 300 ≤ n) (wide : 5*x ≤ 2*(n:ℤ)) (lt : h < g) :
    walks m n (a,b,c) < walks m n (x,y,z) := by
  by_cases inner : x+n ≤ 2*(m:ℤ)
  · exact heavier sa sb hn inner lt
  have l := (loss_le n (show h ≤ g-1 by omega)).trans (lower_H sa hn)
  have u := all_faces sb hn
  -- Use the coordinate-wall estimate three times within the slack of the diagonal comparison.
  have e := side_small_shape (k := g) sb hn large wide (by omega) le_rfl
    (by unfold Shape at sb; omega)
  have t := margin sb hn large wide
  have f : (stay n (top g):ℤ) = 12^n - loss n g := by unfold loss; omega
  omega

/-- With first clearances equal, compare the next losses using the smaller coordinate of each ordered
triple. -/
theorem wide_second (sa : Shape m a b c h) (sb : Shape m x y z h)
    (hn : n = depth m) (large : 300 ≤ n) (wide : 5*x ≤ 2*(n:ℤ)) (lt : c < z) :
    walks m n (a,b,c) < walks m n (x,y,z) := by
  by_cases inner : x+n ≤ 2*(m:ℤ)
  · exact earlier_second sa sb hn inner lt
  have w := wide_shape sb hn wide
  have t := J_six_sevenths (h := h) large (by omega) (h+c)
  unfold dropCount at t
  -- Keep only two of the wall conditions to obtain an upper bound on survivors from the first site.
  have sub : walks m n (a,b,c) ≤ stay n (both (top h) (cap J (h+c))) := by
    rw [walk_box sa (Nat.le_of_eq hn)]
    exact stay_mono fun _ _ u => ⟨u.1,u.2.1⟩
  have e := side_small_shape (k := h+z) sb hn large wide (by omega)
    (by unfold Shape at sb; omega) le_rfl
  have u := all_faces sb hn
  unfold Shape at sa sb
  have p := loss_le (h := h+c) (j := h+z-1) n (by omega)
  have q := loss_le (h := h+z) (j := h+y) n (by omega)
  have d := ratio_below (k := 4) (n := n) (h := h+z-1) (g := h+z)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  omega

end Synergetics.FCC.History.Scalar


namespace Synergetics.FCC
open History History.Scalar
variable {m : ℕ} {p q : Point} {u v : Key}

/-- Enlarged cube for large depth. -/
def InWideCube (m : ℕ) (p : Point) : Prop := 5*peak p ≤ 2*depth m

/-- The earlier canonical triple in diagonal order has more surviving words if it lies in the wide cube.
-/
theorem wide_diagonal_strict (large : 300 ≤ depth m)
    (hu : Canonical m u) (hv : Canonical m v) (wide : 5*u.1 ≤ 2*depth m)
    (d : DiagonalBefore u v) :
    quotient m (depth m) v < quotient m (depth m) u := by
  obtain ⟨x,y,z⟩ := u
  obtain ⟨a,b,c⟩ := v
  obtain ⟨g,sb⟩ := shapes hu
  obtain ⟨h,sa⟩ := shapes hv
  simp only [DiagonalBefore] at d wide sa sb
  have w : 5*(x:ℤ) ≤ 2*(depth m:ℤ) := by omega
  -- Use the first unequal diagonal entry. The last case reduces to the earlier prefix comparison.
  rcases d with dm|⟨dm,d⟩
  · rw [quotient_on_key hu,quotient_on_key hv]
    exact wide_heavier sa sb rfl large w (by unfold Shape at sa sb; omega)
  have e : g = h := by unfold Shape at sa sb; omega
  subst g
  rcases d with l|⟨e,l⟩
  · rw [quotient_on_key hu,quotient_on_key hv]
    exact wide_second sa sb rfl large w (by change (c:ℤ) < z; omega)
  · have hm : 0 < m := by unfold depth at large; omega
    exact quotient_prefix_strict hm le_rfl hu hv (by simp only [PrefixLE]; omega)
      (by simp only [ne_eq,Prod.mk.injEq]; omega)

/-- Transport the strict comparison from canonical triples to sites in the crystal. -/
theorem walks_wide_diagonal_strict (large : 300 ≤ depth m) (hp : Inside m p)
    (hq : Inside m q) (ip : InWideCube m p) (d : DiagonalBefore (key p) (key q)) :
    walks m (depth m) q < walks m (depth m) p := by
  rw [← quotient_correct,← quotient_correct m (depth m) p]
  exact wide_diagonal_strict large ((key_valid ..).mpr hp) ((key_valid ..).mpr hq) ip d

/-- Within the wide cube the terminal count determines the ordered absolute coordinates. -/
theorem terminal_wide_iff_key (large : 300 ≤ depth m) (hp : Inside m p)
    (hq : Inside m q) (ip : InWideCube m p) (iq : InWideCube m q) :
    walks m (depth m) p = walks m (depth m) q ↔ key p = key q := by
  refine ⟨fun e => ?_,orbit_invariant m _⟩
  by_contra ne
  rcases diagonal_total ne with d|d
  · exact (Nat.ne_of_lt (walks_wide_diagonal_strict large hp hq ip d)) e.symm
  · exact (Nat.ne_of_lt (walks_wide_diagonal_strict large hq hp iq d)) e

/-- Within the wide cube terminal equality is equivalent to membership in one orbit. -/
theorem terminal_wide_iff_orbit (large : 300 ≤ depth m) (hp : Inside m p)
    (hq : Inside m q) (ip : InWideCube m p) (iq : InWideCube m q) :
    walks m (depth m) p = walks m (depth m) q ↔ SameOrbit m p q := by
  have hm : 0 < m := by unfold depth at large; omega
  exact (terminal_wide_iff_key large hp hq ip iq).trans (orbit_iff_key_all hm hp hq).symm

/-- The unresolved crossing pairs after both cube comparisons. -/
def FarCrossing (m : ℕ) (u v : Key) : Prop :=
  OuterCrossing m u v ∧ (300 ≤ depth m → 2*depth m < 5*u.1)

/-- At positive scale it suffices to exclude terminal ties for the remaining far crossings. -/
theorem sharp_iff_far (hm : 0 < m) : Sharp m ↔
    ∀ u v : Key, Canonical m u → Canonical m v → FarCrossing m u v →
      quotient m (depth m) u ≠ quotient m (depth m) v := by
  rw [sharp_iff_outer hm]
  refine ⟨fun h u v hu hv c => h u v hu hv c.1,?_⟩
  intro h u v hu hv c e
  apply h u v hu hv _ e
  refine ⟨c, fun big => ?_⟩
  by_contra! small
  exact (Nat.ne_of_lt (wide_diagonal_strict big hu hv small c.1)) e.symm

end Synergetics.FCC


namespace Synergetics.FCC
variable {m : ℕ} {p q : Point} {u v : Key}

/-- Any tie between different keys at large terminal time requires
an earlier difference within about four fifths of the depth. -/
theorem wide_collision_requires_return (large : 300 ≤ depth m) (hu : Canonical m u)
    (hv : Canonical m v) (ne : u ≠ v)
    (eq : quotient m (depth m) u = quotient m (depth m) v) :
    2*depth m < 5*max u.1 v.1 ∧ ∃ s, 5*s ≤ 4*depth m + 7 ∧
      quotient m s u ≠ quotient m s v := by
  have hm : 0 < m := by unfold depth at large; omega
  -- If both peaks met the width bound, either possible strict order would contradict the tie.
  have far : 2*depth m < 5*max u.1 v.1 := by
    by_contra! small
    rcases diagonal_total ne with d|d
    · exact (Nat.ne_of_lt (wide_diagonal_strict large hu hv (by omega) d)) eq.symm
    · exact (Nat.ne_of_lt (wide_diagonal_strict large hv hu (by omega) d)) eq
  obtain ⟨s,_,hs,d⟩ := (collision_requires_return hm le_rfl hu hv ne eq).2
  exact ⟨far,s,by unfold depth at *; omega,d⟩

/-- The final count and a shorter initial segment suffice globally. -/
theorem short_history_iff_orbit (large : 300 ≤ depth m) (hp : Inside m p)
    (hq : Inside m q) :
    (walks m (depth m) p = walks m (depth m) q ∧
    ∀ s, 5*s ≤ 4*depth m + 7 → walks m s p = walks m s q) ↔ SameOrbit m p q := by
  have hm : 0 < m := by unfold depth at large; omega
  rw [orbit_iff_key_all hm hp hq]
  refine ⟨fun h => ?_,fun e => ⟨orbit_invariant m _ e,fun _ _ => orbit_invariant m _ e⟩⟩
  by_contra ne
  have e : quotient m (depth m) (key p) = quotient m (depth m) (key q) := by
    rw [quotient_correct,quotient_correct,h.1]
  -- A terminal tie at different keys would already have split within the supplied initial segment.
  obtain ⟨s,hs,d⟩ := (wide_collision_requires_return large ((key_valid ..).mpr hp)
    ((key_valid ..).mpr hq) ne e).2
  rw [quotient_correct,quotient_correct,h.2 s hs] at d
  exact d rfl

end Synergetics.FCC
