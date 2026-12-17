import Mathlib.Data.ZMod.Basic

/-!
# FCC triality

These are elementary facts about the even-sum integer lattice. No novelty
is claimed. The obstruction assumes invariance under all three coordinate
half-turns. It does not classify arbitrary additive maps.

What is proved, in plain words. The FCC lattice is the set of integer triples whose sum is
even. Half the coordinate sum, reduced modulo 3, is an additive map `triality` from the
lattice to `Z/3`, and it is not zero. Conversely, any additive map to `Z/3` that is
unchanged by each of the three coordinate half-turns (rotation by 180 degrees about the x, y
or z axis) is zero. So the nonzero mod-3 label cannot be invariant under all three half-turns; it measures
the
coordinate sum, which locates a layer along the direction `(1,1,1)`; triality records the
layer index modulo 3.

Idea of the argument. Division by two is additive on even integers (the two halves of the
sum add, because no remainder is lost). For the obstruction: a vector `v` plus its three
half-turn images is the zero vector, since in each coordinate two of the four vectors carry
the entry and two carry its negative. An invariant additive map `f` sends that relation to
`4 f(v) = 0`, and in `Z/3` this forces `f(v) = 0` because 4 is a unit there.

Published background on the FCC lattice. The catalogue identifies the lattice `D3` with the
face-centred cubic lattice ([NebeCatalogue2026], comments field). That `D3` is the even-sum
integer triples is not stated there. It follows directly: the vectors `(1,1,0)`, `(1,0,1)`,
`(0,1,1)` have determinant of absolute value 2, so they span an index-2 subgroup of the
integer triples, and they lie in the even-sum subgroup, which also has index 2, so they span
it. Face-centred cubic packing consists of triangular layers stacked in the pattern ABCABC, so
every third layer repeats ([WikiClosePacking2026], section on positioning and spacing). We did
not find in the sources consulted the explicit identification "the layers perpendicular to
(1,1,1) are the planes of constant coordinate sum, labelled by half the sum modulo 3". The
plane `x + y + z = 2k` has label `k` modulo 3. To see the ABC pattern, project the layers
onto the plane `x + y + z = 0`. Moving up one layer translates the projected lattice by
`(1/3, 1/3, -2/3)`; one or two such shifts give noninteger coordinates, while three give the
integer vector `(1, 1, -2)` of the plane lattice. The Lean definition formalizes the label,
and the projection argument explains its geometric meaning. The invariance obstruction is
elementary and we did not look for a published form of it.

References.

* [NebeCatalogue2026] Catalogue of Lattices (page hosted at RWTH Aachen by Gabriele Nebe),
  "The Lattice D3", page read 2026-12-17 (no identifier; catalogue entry only). Comment: this
  is the face-centred cubic lattice.
* [WikiClosePacking2026] Wikipedia contributors, "Close-packing of equal spheres", Wikipedia,
  page read 2026-12-17 (no identifier). Section on positioning and spacing: FCC is ABC ABC
  stacking.
-/

namespace Connections.FccTriality

/-- The FCC lattice in integer coordinates: triples of integers with even sum, closed under
addition and negation, so an additive subgroup of the integer triples. -/
def fcc : AddSubgroup (Prod Int (Prod Int Int)) where
  carrier := {v | (v.1 + v.2.1 + v.2.2) % 2 = 0}
  zero_mem' := by change (0 : Int) % 2 = 0; decide
  add_mem' := by
    rintro a b ha hb
    change (a.1 + a.2.1 + a.2.2) % 2 = 0 at ha
    change (b.1 + b.2.1 + b.2.2) % 2 = 0 at hb
    change (a.1 + b.1 + (a.2.1 + b.2.1) + (a.2.2 + b.2.2)) % 2 = 0
    omega
  neg_mem' := by
    intro a ha
    change (a.1 + a.2.1 + a.2.2) % 2 = 0 at ha
    change (-a.1 + -a.2.1 + -a.2.2) % 2 = 0
    omega

/-- Half the coordinate sum of an FCC vector, as an integer. The sum is even, so the integer
division by two loses nothing. -/
def halfSum (v : fcc) : Int := (v.val.1 + v.val.2.1 + v.val.2.2) / 2

/-- Even coordinate sums make division by two additive before reduction: the half-sum of
`u + v` is the half-sum of `u` plus the half-sum of `v`. -/
theorem halfSum_add (u v : fcc) : halfSum (u + v) = halfSum u + halfSum v := by
  -- Write the coordinate sums of `u` and `v`, both even.
  let a := u.val
  have ha := u.property
  let b := v.val
  have hb := v.property
  change (a.1 + a.2.1 + a.2.2) % 2 = 0 at ha
  change (b.1 + b.2.1 + b.2.2) % 2 = 0 at hb
  change (a.1 + b.1 + (a.2.1 + b.2.1) + (a.2.2 + b.2.2)) / 2 =
    (a.1 + a.2.1 + a.2.2) / 2 + (b.1 + b.2.1 + b.2.2) / 2
  -- With `m = sum a` and `n = sum b` both even, `(m + n) / 2 = m / 2 + n / 2` in the
  -- integers; `omega` decides this linear fact about even numbers and division by two.
  omega

/-- Half the coordinate sum reduced modulo three. It distinguishes the three repeating
in-plane positions of the layers perpendicular to the (1,1,1) direction (the ABC stacking).
The name refers to this mod-3 label only, not to D4 or Spin(8) triality. -/
def triality : AddMonoidHom fcc (ZMod 3) where
  toFun v := (halfSum v : ZMod 3)
  map_zero' := by change ((0 : Int) : ZMod 3) = 0; exact Int.cast_zero
  map_add' u v := by rw [halfSum_add, Int.cast_add]

/-- The label is not the zero map: the lattice vector `(1, 1, 0)` has half-sum one, which is
not zero modulo 3. -/
theorem triality_ne_zero : triality = 0 -> False := by
  intro h
  let p : fcc := Subtype.mk (1, 1, 0) (by change (2 : Int) % 2 = 0; decide)
  have hp : ((1 : Int) : ZMod 3) = 0 := DFunLike.congr_fun h p
  rw [Int.cast_one] at hp
  exact one_ne_zero hp

/-- Half-turn about the x axis: keeps the first coordinate, negates the other two. It keeps
the coordinate sum even, so it maps the lattice to itself. -/
def turnX (v : fcc) : fcc :=
  Subtype.mk (v.val.1, -v.val.2.1, -v.val.2.2) (by
    have h : (v.val.1 + v.val.2.1 + v.val.2.2) % 2 = 0 := v.property
    change (v.val.1 + -v.val.2.1 + -v.val.2.2) % 2 = 0
    omega)

/-- Half-turn about the y axis: keeps the second coordinate, negates the other two. -/
def turnY (v : fcc) : fcc :=
  Subtype.mk (-v.val.1, v.val.2.1, -v.val.2.2) (by
    have h : (v.val.1 + v.val.2.1 + v.val.2.2) % 2 = 0 := v.property
    change (-v.val.1 + v.val.2.1 + -v.val.2.2) % 2 = 0
    omega)

/-- Half-turn about the z axis: keeps the third coordinate, negates the other two. -/
def turnZ (v : fcc) : fcc :=
  Subtype.mk (-v.val.1, -v.val.2.1, v.val.2.2) (by
    have h : (v.val.1 + v.val.2.1 + v.val.2.2) % 2 = 0 := v.property
    change (-v.val.1 + -v.val.2.1 + v.val.2.2) % 2 = 0
    omega)

/-- An additive map from the FCC lattice to `Z/3` that is invariant under the three
coordinate half-turns vanishes. The sum of a vector and its three half-turn images is zero,
so the map gives `f v + f v + f v + f v = 0`, and four equal terms sum to zero in `Z/3`
only if the term is zero. -/
theorem invariant_eq_zero (f : AddMonoidHom fcc (ZMod 3))
    (hx : forall v, f (turnX v) = f v)
    (hy : forall v, f (turnY v) = f v)
    (hz : forall v, f (turnZ v) = f v) : f = 0 := by
  apply DFunLike.ext
  intro v
  -- `v + turnX v + turnY v + turnZ v = 0`: in each coordinate, two of the four vectors carry
  -- the entry `a` and two carry `-a`, so each coordinate sums to `a + a - a - a = 0`.
  have sum : v + turnX v + turnY v + turnZ v = 0 := by
    apply Subtype.ext
    simp [turnX, turnY, turnZ, Prod.ext_iff, add_assoc]
  -- Apply the additive map `f` to that relation; invariance replaces each image by `f v`.
  have h := congrArg f sum
  rw [map_add, map_add, map_add, hx, hy, hz, map_zero] at h
  -- In `Z/3`, `4 a = 0` implies `a = 0`: checked over the three values of `a`.
  have cancel : forall a : ZMod 3, a + a + a + a = 0 -> a = 0 := by decide
  exact cancel (f v) h

end Connections.FccTriality
