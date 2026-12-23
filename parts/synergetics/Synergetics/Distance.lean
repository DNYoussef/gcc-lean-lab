import Synergetics.FCCShell

/-!
# Frequency and shortest paths

A step joins two sites at normalized squared distance one. A path starting
at the origin stays in the FCC lattice. Each shell is exactly a distance
sphere of this graph, even though it need not be a Euclidean sphere.

The distance in `shell_iff_shortest` is the larger of the greatest
absolute coordinate and half the sum of the absolute values, for sites of even
coordinate sum. A step changes two coordinates by one. The two lower
bounds are sharp together because a move in two coordinates of
largest magnitude reaches the previous shell. At zero the
rule for that coordinate takes a positive step.

[GastineauTogni2021], Proposition 1, pp. 1004-1005, gives the same
distance in layers. Their coordinates for the displacement (x,y,z)
are ((x+y)/2,(x-y)/2,z). Their proof splits according to which
horizontal displacements exceed half the height change.

For positive radii `distance_count` agrees with the FCC case of
[ConwaySloane1997], Theorem 4.1, pp. 2387-2388. They count a stack
of hexagonal sections. Here the shell count comes from two opposite
parts of the coordinate shell, and radius zero gives just the origin.

References
[GastineauTogni2021] Nicolas Gastineau and Olivier Togni.
Coloring of the dth power of the face-centered cubic grid.
Discussiones Mathematicae Graph Theory 41, 1001-1020, 2021. doi:10.7151/dmgt.2257

[ConwaySloane1997] J. H. Conway and N. J. A. Sloane.
Low-dimensional lattices. VII. Coordination sequences.
Proc. R. Soc. Lond. A 453, 2369-2389, 1997. doi:10.1098/rspa.1997.0126
-/
namespace Synergetics.Lattice
open Set

/-- Replacing a coordinate by its absolute value preserves parity, so the total remains even. -/
private theorem abs_parity {p : Site} (h : fcc p) :
    2 ∣ |p 0| + |p 1| + |p 2| := by
  unfold fcc at h
  -- Each sign choice changes the sum by twice an integer.
  simp only [abs_eq_max_neg]
  omega

/-- For integers between minus one and one, squaring is the same as taking absolute value. -/
private theorem small_square {x : ℤ} (h : |x| ≤ 1) : x^2 = |x| := by
  rw [abs_eq_max_neg] at h
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl | rfl <;> norm_num

/-- A square at most two rules out both tails beyond the three possible unit-step values. -/
private theorem small_abs {x : ℤ} (h : x^2 ≤ 2) : |x| ≤ 1 := by
  -- An integer outside this interval has square at least four.
  rw [abs_le]
  constructor
  · by_contra! hl
    have : x ≤ -2 := by omega
    nlinarith
  · by_contra! hr
    have : 2 ≤ x := by omega
    nlinarith

/-- A unit shell step is exactly a displacement of raw squared length two. -/
theorem first_shell (p : Site) :
    p ∈ shell 1 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 2 := by
  constructor
  · intro hp
    -- The boundary excludes zero. The even sum of absolute values can therefore only be two.
    have h := abs_parity hp.1
    simp only [shell, mem_setOf_eq, Nat.cast_one] at hp
    rw [small_square hp.2.1, small_square hp.2.2.1, small_square hp.2.2.2.1]
    have := abs_nonneg (p 0)
    have := abs_nonneg (p 1)
    have := abs_nonneg (p 2)
    omega
  · intro h
    -- Each square is bounded by their sum, so the absolute values again equal the squares.
    have a := small_abs (x := p 0) (by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
    have b := small_abs (x := p 1) (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)])
    have c := small_abs (x := p 2) (by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)])
    rw [small_square a, small_square b, small_square c] at h
    -- Their sum supplies both even parity and a tight face inequality.
    have he : fcc p := by
      unfold fcc
      simp only [abs_eq_max_neg] at h
      omega
    simp only [shell, mem_setOf_eq, Nat.cast_one]
    exact ⟨he, a, b, c, by omega, Or.inr (Or.inr (Or.inr (by omega)))⟩

/-- Dividing the raw squared length by two makes the nearest-neighbor length one. -/
theorem neighbor_iff (p q : Site) : q-p ∈ shell 1 ↔ edgeSq (embed p) (embed q) = 1 := by
  rw [first_shell, edgeSq, div_eq_iff (by norm_num : (2:ℝ) ≠ 0), one_mul]
  simp only [Pi.sub_apply, embed]
  norm_cast

/-- Reach a site from the origin by exactly the indicated number of first-shell moves. -/
inductive Walk : ℕ → Site → Prop where
  | origin : Walk 0 0
  | next {n : ℕ} {p q : Site} : Walk n p → q-p ∈ shell 1 → Walk (n+1) q

/-- The length must be attained as well as no greater than every competing length. -/
def shortest (n : ℕ) (p : Site) : Prop :=
  Walk n p ∧ ∀ m, Walk m p → n ≤ m

/-- A step changes two coordinates by one. Each absolute coordinate changes by at most
one and the sum of absolute coordinates changes by at most two. -/
theorem walk_bounds {m : ℕ} {p : Site} (h : Walk m p) :
    fcc p ∧ |p 0| ≤ (m:ℤ) ∧ |p 1| ≤ (m:ℤ) ∧ |p 2| ≤ (m:ℤ) ∧
    |p 0| + |p 1| + |p 2| ≤ 2*(m:ℤ) := by
  induction h with
  | origin => simp [fcc]
  | @next n p q _ step ih =>
    -- Apply the triangle inequality to each coordinate before adding the three step costs.
    have ht (i : Fin 3) : |q i| ≤ |(q-p) i| + |p i| := by
      simpa only [Pi.sub_apply, sub_add_cancel] using abs_add_le ((q-p) i) (p i)
    have h₀ := ht 0
    have h₁ := ht 1
    have h₂ := ht 2
    -- The previous site and the displacement both have even sum. Hence their sum is also an FCC site.
    have hp := step.1
    have he : fcc q := by
      have hpp := ih.1
      simp only [fcc, Pi.sub_apply] at hp hpp ⊢
      omega
    simp only [shell, mem_setOf_eq, Nat.cast_one] at step
    exact ⟨he,by omega,by omega,by omega,by omega⟩

/-- Move one integer step towards zero, choosing one as the successor of zero. -/
private def down (x : ℤ) := if 0 < x then x-1 else x+1

/-- The move has unit length. It reduces the magnitude by one except at zero. -/
private theorem down_props (x : ℤ) :
    (x - down x)^2 = 1 ∧ (|down x| = |x| - 1 ∨ (x = 0 ∧ |down x| = 1)) := by
  unfold down
  -- Separate the sign cases. Squaring the difference gives one even in the exceptional case.
  split
  · constructor
    · ring
    · left; simp only [abs_eq_max_neg]; omega
  · constructor
    · ring
    · simp only [abs_eq_max_neg]; omega

/-- Test three coordinate bounds and their sum, requiring equality in at least one bound. -/
private def boundary (n : ℕ) (x y z : ℤ) : Prop :=
  x ≤ (n:ℤ) ∧ y ≤ (n:ℤ) ∧ z ≤ (n:ℤ) ∧ x+y+z ≤ 2*(n:ℤ) ∧
  (x = (n:ℤ) ∨ y = (n:ℤ) ∨ z = (n:ℤ) ∨ x+y+z = 2*(n:ℤ))

/-- Exchanging the first and last coordinates preserves every boundary test up to order. -/
private theorem swap_xz (n : ℕ) (x y z : ℤ) :
    boundary n x y z ↔ boundary n z y x := by unfold boundary; omega

/-- Swapping the last two coordinates also preserves the boundary test. -/
private theorem swap_yz (n : ℕ) (x y z : ℤ) :
    boundary n x y z ↔ boundary n x z y := by unfold boundary; omega

/-- Leave one coordinate of least magnitude fixed. On a moving coordinate at zero,
`down` chooses the positive step. Either sign gives the same parity. -/
private theorem retreat {n : ℕ} {x y z : ℤ}
    (hb : boundary (n+1) |x| |y| |z|) (he : 2 ∣ |x|+|y|+|z|)
    (hzx : |z| ≤ |x|) (hzy : |z| ≤ |y|) :
    boundary n |down x| |down y| |z| := by
  -- Ordinarily both magnitudes drop and the sum falls by two.
  have ha := (down_props x).2
  have hc := (down_props y).2
  have hx' := abs_nonneg (down x)
  have hy' := abs_nonneg (down y)
  have hz' := abs_nonneg z
  unfold boundary at *
  -- If a chosen coordinate is zero, the fixed one is zero too. Even parity controls the remaining
  -- bound.
  rcases ha with h | ⟨rfl,h⟩ <;> rcases hc with k | ⟨rfl,k⟩
  all_goals try simp only [abs_zero] at *
  all_goals omega

/-- Every site on a positive shell has a first-shell neighbor on the previous shell. -/
private theorem back_step {n : ℕ} {p : Site} (hp : p ∈ shell (n+1)) :
    ∃ q, q ∈ shell n ∧ p-q ∈ shell 1 := by
  have he := abs_parity hp.1
  have hb : boundary (n+1) |p 0| |p 1| |p 2| := hp.2
  -- It suffices to verify the new boundary and squared displacement. Subtraction gives parity for
  -- free.
  have build (q : Site) (h : boundary n |q 0| |q 1| |q 2|)
      (hs : (p 0 - q 0)^2 + (p 1 - q 1)^2 + (p 2 - q 2)^2 = 2) :
      ∃ q, q ∈ shell n ∧ p-q ∈ shell 1 := by
    have step := (first_shell (p-q)).mpr hs
    exact ⟨q, ⟨by simpa using fcc_sub hp.1 step.1, h⟩, step⟩
  -- The squared differences will be one, one and zero in some order.
  have dx := (down_props (p 0)).1
  have dy := (down_props (p 1)).1
  have dz := (down_props (p 2)).1
  -- Choose a smallest coordinate to hold fixed. In the other cases permute it into the last position.
  by_cases h : |p 2| ≤ |p 0| ∧ |p 2| ≤ |p 1|
  · refine build ![down (p 0), down (p 1), p 2] ?_ ?_
    · exact retreat hb he h.1 h.2
    · change (p 0-down (p 0))^2 + (p 1-down (p 1))^2 + (p 2-p 2)^2 = 2
      norm_num [dx,dy]
  by_cases h' : |p 1| ≤ |p 0| ∧ |p 1| ≤ |p 2|
  · refine build ![down (p 0), p 1, down (p 2)] ?_ ?_
    · rw [swap_yz] at hb ⊢
      exact retreat (x := p 0) (y := p 2) (z := p 1) hb (by omega) h'.1 h'.2
    · change (p 0-down (p 0))^2 + (p 1-p 1)^2 + (p 2-down (p 2))^2 = 2
      norm_num [dx,dz]
  · refine build ![p 0, down (p 1), down (p 2)] ?_ ?_
    · rw [swap_xz] at hb ⊢
      exact retreat (x := p 2) (y := p 1) (z := p 0) hb (by omega) (by omega) (by omega)
    · change (p 0-p 0)^2 + (p 1-down (p 1))^2 + (p 2-down (p 2))^2 = 2
      norm_num [dy,dz]

/-- Following predecessors constructs a walk. A tight shell bound rules out any shorter one. -/
theorem shell_shortest {n : ℕ} {p : Site} (hp : p ∈ shell n) :
    shortest n p := by
  constructor
  -- Build the walk outwards by appending a step to a walk on the preceding shell.
  · induction n generalizing p with
    | zero =>
      rw [shell_zero, mem_singleton_iff] at hp
      subst p
      exact .origin
    | succ n ih =>
      obtain ⟨q,hq,step⟩ := back_step hp
      exact .next (ih hq) step
  -- Every competing length must meet the tight coordinate or total bound.
  · intro m hm
    have := walk_bounds hm
    simp only [shell, mem_setOf_eq] at hp
    omega

/-- Each FCC site has a shell index given by the largest of the four necessary bounds. -/
theorem some_shell {p : Site} (h : fcc p) : ∃ n, p ∈ shell n := by
  have he := abs_parity h
  have ha := abs_nonneg (p 0)
  have hb := abs_nonneg (p 1)
  have hc := abs_nonneg (p 2)
  -- The half-sum is integral by parity. A maximum attains at least one of its defining bounds.
  refine ⟨(max (max |p 0| |p 1|) (max |p 2| ((|p 0|+|p 1|+|p 2|)/2))).toNat, h, ?_⟩
  omega

/-- Shell membership characterizes graph distance from the origin, including at radius zero. -/
theorem shell_iff_shortest (p : Site) (n : ℕ) : p ∈ shell n ↔ shortest n p := by
  refine ⟨shell_shortest, fun h => ?_⟩
  -- An attained length gives a lattice site. Its shell already supplies a shortest length, so compare
  -- both.
  obtain ⟨m,hm⟩ := some_shell (walk_bounds h.1).1
  have g := shell_shortest hm
  rwa [le_antisymm (h.2 m g.1) (g.2 n h.1)]

/-- Count the graph sphere by transferring the coordinate shell count, separating radius zero. -/
theorem distance_count (n : ℕ) :
    {p : Site | shortest n p}.ncard = if n = 0 then 1 else 10*n^2 + 2 := by
  -- Identify the two sets point by point before using their cardinalities.
  have he : {p : Site | shortest n p} = shell n := Set.ext fun p => (shell_iff_shortest p n).symm
  rw [he]
  split
  · subst n
    rw [shell_zero, ncard_singleton]
  · exact shell_count (by omega)

end Synergetics.Lattice
