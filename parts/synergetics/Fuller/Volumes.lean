/-
Fuller/Volumes.lean

Volumes in tetrahedron units, from coordinates.

Model. The isotropic vector matrix is the set of integer points with
even coordinate sum. Nearest neighbours differ by a signed permutation
of (1, 1, 0), so the unit edge has coordinate length sqrt 2, and the
regular unit tetrahedron (0,0,0), (1,1,0), (1,0,1), (0,1,1) has
determinant 2 in absolute value. Hence

    tetravolume = |det| / 2.

What is proved: every tetrahedron with corners on the matrix has a
whole-number tetravolume. This is an integrality statement in a
specified lattice model. It does not cover all choices of corners.

What Lean certifies for the solids below: the sum of the absolute
values of the determinants of the listed triangles, each joined to the
origin (or to one corner). That sum is twice a tetravolume.
What was checked outside Lean (by hand, and independently re-derived
outside Lean): that the listed triangles are
exactly the faces of the named solid that do not pass through the apex
of the fan (all faces when the apex is the centre; the three far faces
for the cube seen from a corner), that the fan covers the solid without
overlap, and so that half the sum is its tetravolume.

To see why the factor of two appears, add columns one and two of the
edge matrix to its third column. This leaves the determinant unchanged.
Each entry of that column is even. Expanding instead with the three
explicit half sums gives the witness in `det3_even_of_even_rows`.
The unit tetrahedron has determinant of absolute value two. In the
usual integer grid the same tetrahedron therefore has normalized volume
two. Here it sets the unit. Compare [BlancoSantos2018], page 2.

Section 987.051 of [Fuller1979] assigns the vector equilibrium volume
20. Our check uses a list of triangles. Repeating one nonzero term in
that list would increase the sum, even if the union of the triangles
stayed fixed. Reading a determinant sum as a solid's volume therefore
needs the geometric checks above.

References
[BlancoSantos2018] Monica Blanco and Francisco Santos.
Non-spanning lattice 3-polytopes.
Preprint, version 3, 2018. arxiv:1711.07603
[Fuller1979] R. Buckminster Fuller with E. J. Applewhite.
Synergetics 2: Explorations in the Geometry of Thinking.
Macmillan, 1979. isbn:0-02-541880-7
-/
import Mathlib

namespace Fuller

/-- Determinant of the integer matrix with rows (a1 a2 a3), (b1 b2 b3), (c1 c2 c3). -/
def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) : Int :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- If every row has an even sum, the determinant is even. -/
theorem det3_even_of_even_rows (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int)
    (ha : Even (a1 + a2 + a3)) (hb : Even (b1 + b2 + b3)) (hc : Even (c1 + c2 + c3)) :
    Even (det3 a1 a2 a3 b1 b2 b3 c1 c2 c3) := by
  match ha, hb, hc with
  | Exists.intro k hk, Exists.intro l hl, Exists.intro m hm =>
    have e1 : a3 = k + k - a1 - a2 := by linarith
    have e2 : b3 = l + l - b1 - b2 := by linarith
    have e3 : c3 = m + m - c1 - c2 := by linarith
    subst e1 e2 e3
    refine Exists.intro
      (a1 * (b2 * m - l * c2) - a2 * (b1 * m - l * c1) + k * (b1 * c2 - b2 * c1)) ?_
    unfold det3
    ring

/-- A point with integer coordinates. -/
structure Pt where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- The point lies on the isotropic vector matrix. -/
def Pt.onMatrix (p : Pt) : Prop := Even (p.x + p.y + p.z)

/-- Subtract a common vertex to obtain an integer edge vector. -/
def Pt.sub (p q : Pt) : Pt := Pt.mk (p.x - q.x) (p.y - q.y) (p.z - q.z)

/-- A difference of points with even coordinate sums again has an even sum. -/
theorem Pt.sub_onMatrix (p q : Pt) (hp : p.onMatrix) (hq : q.onMatrix) :
    (p.sub q).onMatrix := by
  unfold Pt.onMatrix Pt.sub at *
  have e : p.x - q.x + (p.y - q.y) + (p.z - q.z) = (p.x + p.y + p.z) - (q.x + q.y + q.z) := by
    ring
  show Even (p.x - q.x + (p.y - q.y) + (p.z - q.z))
  rw [e]
  exact Even.sub hp hq

/-- The signed determinant of three row vectors, before taking its absolute value. -/
def detPts (u v w : Pt) : Int := det3 u.x u.y u.z v.x v.y v.z w.x w.y w.z

/-- Twice the tetravolume of the tetrahedron o u v w. -/
def twiceTetravolume (o u v w : Pt) : Nat :=
  (detPts (u.sub o) (v.sub o) (w.sub o)).natAbs

/-- Tetravolume of the tetrahedron o u v w (rounded down if not whole). -/
def tetravolume (o u v w : Pt) : Nat := twiceTetravolume o u v w / 2

/-- Corners on the matrix give a whole-number tetravolume: nothing is
lost in the division by two. -/
theorem tetravolume_whole (o u v w : Pt)
    (ho : o.onMatrix) (hu : u.onMatrix) (hv : v.onMatrix) (hw : w.onMatrix) :
    2 * tetravolume o u v w = twiceTetravolume o u v w := by
  have h : Even (detPts (u.sub o) (v.sub o) (w.sub o)) :=
    det3_even_of_even_rows _ _ _ _ _ _ _ _ _
      (Pt.sub_onMatrix u o hu ho) (Pt.sub_onMatrix v o hv ho) (Pt.sub_onMatrix w o hw ho)
  have h2 : Even (detPts (u.sub o) (v.sub o) (w.sub o)).natAbs := Int.natAbs_even.mpr h
  unfold tetravolume twiceTetravolume
  exact Nat.mul_div_cancel' h2.two_dvd

/-- The unit tetrahedron has absolute determinant 2, so tetravolume exactly 1
(the second statement alone could hide a rounding). -/
theorem unit_tetrahedron_twice :
    twiceTetravolume (Pt.mk 0 0 0) (Pt.mk 1 1 0) (Pt.mk 1 0 1) (Pt.mk 0 1 1) = 2 := by decide

/-- The chosen tetrahedron sets the volume unit. The preceding result checks the numerator. -/
theorem unit_tetrahedron :
    tetravolume (Pt.mk 0 0 0) (Pt.mk 1 1 0) (Pt.mk 1 0 1) (Pt.mk 0 1 1) = 1 := by decide

/-- A corner off the matrix can give a half: one eighth of an octahedron,
corners (0,0,0), (1,1,0), (1,0,1) on the matrix and (1,0,0) off it. -/
theorem off_matrix_half :
    twiceTetravolume (Pt.mk 0 0 0) (Pt.mk 1 1 0) (Pt.mk 1 0 1) (Pt.mk 1 0 0) = 1 := by decide

/-! ## Solids as fans of tetrahedra from the origin -/

/-- An ordered triple of integer points. The type also permits collinear points and repetitions. -/
structure Tri where
  a : Pt
  b : Pt
  c : Pt

/-- Both sign choices, each listed once, for generating faces by symmetry. -/
def signs : List Int := [1, -1]

/-- Sum of twice the tetravolumes of the tetrahedra (origin, t), counted
with multiplicity. This is twice the volume of their union only when
their interiors do not overlap, which Lean does not check. -/
def twiceFanVolume (ts : List Tri) : Nat :=
  (ts.map fun t => (detPts t.a t.b t.c).natAbs).sum

/-- Octahedron with corners (+-1, 0, 0), (0, +-1, 0), (0, 0, +-1): eight faces. -/
def octahedronFaces : List Tri :=
  signs.flatMap fun s1 => signs.flatMap fun s2 => signs.map fun s3 =>
    Tri.mk (Pt.mk s1 0 0) (Pt.mk 0 s2 0) (Pt.mk 0 0 s3)

/-- Eight triangles each contribute one to the doubled sum. -/
theorem octahedron_volume : twiceFanVolume octahedronFaces = 2 * 4 := by decide

/-- Cube with corners in {0, 1}^3 (face diagonal = unit edge), seen from
the corner at the origin: the three far faces, two triangles each. -/
def cubeFaces : List Tri :=
  [ Tri.mk (Pt.mk 1 0 0) (Pt.mk 1 1 0) (Pt.mk 1 1 1),
    Tri.mk (Pt.mk 1 0 0) (Pt.mk 1 1 1) (Pt.mk 1 0 1),
    Tri.mk (Pt.mk 0 1 0) (Pt.mk 1 1 0) (Pt.mk 1 1 1),
    Tri.mk (Pt.mk 0 1 0) (Pt.mk 1 1 1) (Pt.mk 0 1 1),
    Tri.mk (Pt.mk 0 0 1) (Pt.mk 1 0 1) (Pt.mk 1 1 1),
    Tri.mk (Pt.mk 0 0 1) (Pt.mk 1 1 1) (Pt.mk 0 1 1) ]

/-- The six listed triangles contribute six in doubled units. -/
theorem cube_volume : twiceFanVolume cubeFaces = 2 * 3 := by decide

/-- Vector equilibrium, corners the signed permutations of (1, 1, 0):
eight triangles and six squares, each square cut in two. -/
def veFaces : List Tri :=
  (signs.flatMap fun s1 => signs.flatMap fun s2 => signs.map fun s3 =>
    Tri.mk (Pt.mk s1 s2 0) (Pt.mk s1 0 s3) (Pt.mk 0 s2 s3))
  ++ (signs.flatMap fun s =>
    [ Tri.mk (Pt.mk s 1 0) (Pt.mk s 0 1) (Pt.mk s (-1) 0),
      Tri.mk (Pt.mk s 1 0) (Pt.mk s (-1) 0) (Pt.mk s 0 (-1)),
      Tri.mk (Pt.mk 1 s 0) (Pt.mk 0 s 1) (Pt.mk (-1) s 0),
      Tri.mk (Pt.mk 1 s 0) (Pt.mk (-1) s 0) (Pt.mk 0 s (-1)),
      Tri.mk (Pt.mk 1 0 s) (Pt.mk 0 1 s) (Pt.mk (-1) 0 s),
      Tri.mk (Pt.mk 1 0 s) (Pt.mk (-1) 0 s) (Pt.mk 0 (-1) s) ])

/-- 8 triangular faces plus 6 squares cut into 12 triangles. -/
theorem ve_triangle_count : veFaces.length = 8 + 12 := by decide
/-- The twenty listed triangles have combined absolute determinant forty. -/
theorem ve_volume : twiceFanVolume veFaces = 2 * 20 := by decide

/-- Rhombic dodecahedron at double scale, corners (+-2, 0, 0) and its
permutations together with (+-1, +-1, +-1): twelve rhombi, each cut in
two along the diagonal joining its two axis corners. -/
def rhombicDodecahedron2Faces : List Tri :=
  signs.flatMap fun s1 => signs.flatMap fun s2 =>
    [ Tri.mk (Pt.mk (2 * s1) 0 0) (Pt.mk 0 (2 * s2) 0) (Pt.mk s1 s2 1),
      Tri.mk (Pt.mk (2 * s1) 0 0) (Pt.mk 0 (2 * s2) 0) (Pt.mk s1 s2 (-1)),
      Tri.mk (Pt.mk (2 * s1) 0 0) (Pt.mk 0 0 (2 * s2)) (Pt.mk s1 1 s2),
      Tri.mk (Pt.mk (2 * s1) 0 0) (Pt.mk 0 0 (2 * s2)) (Pt.mk s1 (-1) s2),
      Tri.mk (Pt.mk 0 (2 * s1) 0) (Pt.mk 0 0 (2 * s2)) (Pt.mk 1 s1 s2),
      Tri.mk (Pt.mk 0 (2 * s1) 0) (Pt.mk 0 0 (2 * s2)) (Pt.mk (-1) s1 s2) ]

/-- 12 rhombic faces cut into 24 triangles. -/
theorem rhombic_dodecahedron2_triangle_count :
    rhombicDodecahedron2Faces.length = 2 * 12 := by decide

/-- Ledger syn1_04-C39: the "48" rhombic dodecahedron is the double-scale
solid. Its face centres are the corners of the vector equilibrium of
20 above (checked outside Lean), so 48 and 20 belong to the same
construction. -/
theorem rhombic_dodecahedron2_volume :
    twiceFanVolume rhombicDodecahedron2Faces = 2 * 48 := by decide

/-- The same fan is 8 x 6: halving every coordinate divides volume by
eight (cubic scaling, not proved here) and gives the half-scale solid
of volume 6, the domain of one ball. -/
theorem rhombic_dodecahedron2_is_eight_sixes :
    twiceFanVolume rhombicDodecahedron2Faces = 2 * (8 * 6) := by decide

end Fuller
