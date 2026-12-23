/-
Fuller/Counts.lean

First certified facts from the reading of Synergetics 1 and 2.

Four kinds of statement appear. Every theorem is ARITHMETIC unless its
own comment, or the comment on the group it sits in, says otherwise:
  ARITHMETIC  a numeric identity; Lean certifies the arithmetic only.
  COUNT       a finite enumeration carried out inside Lean.
  FORMULA     a property of a formula whose link to the geometry was
              checked outside Lean (convex hull computation, two
              independent derivations) and is not proved here.
  PRINTED     what the book prints is a transcription claim; Lean only
              certifies that it differs from the computed value.

Revision 2, after an independent re-derivation outside Lean (2026-12-14).

The source for the section numbers is the combined digital text with
1997 notices. [Fuller1975] identifies the first print volume. For the
power table and contraction I also checked the [Fuller1979] scan.
Section 222.01 supplies the shell polynomial. Adding one shell at a
time tests its cumulative count. The decomposition explains the face
terms but does not construct a sphere packing.

The split of a total can fail even when the total agrees. Section
942.73 allocates 18,432 modules between A and B. The grid rules below
give the same total with 384 fewer A modules. This compares two ways of
accounting. An assertion about a physical packing also needs a proof
that the listed grid cells and weights describe that packing.

The following comparisons use the stated conventions.

* Section 974.02 gives 366 for the remainder and uses 336 in the very
  next fraction. Subtract 144 from 480 to distinguish the two.
* The last row of Table 955.41 (combined PDF, pp. 932-933) prints a fraction whose numerator looks
  like the letter l. The comparison reads it as one ninth.
* Compare the value 1.192 in section 982.54(c) with the discussion of
  power in [Fuller1979], 986.208. Table 986.209 gives 1.193242693 for
  S9. The earlier factor cubed corresponds to S3 cubed in that table.
  The two rational bounds below explain the rounding to three places.
* Section 1238.52 in Synergetics 2 (1979), p. 460, starts group seven
  with 13. The combined digital text (pp. 1503-1504) drops those two
  digits, leaving 69. Restoring them recovers the 71-digit product
  of the displayed prime powers. The discrepancy is edition-specific.

Section 938.13 describes a contraction. The last two proofs compare
values of a proposed volume formula. They make no claim about all
measures of size along a physical mechanism.

References
[Fuller1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X
[Fuller1979] R. Buckminster Fuller with E. J. Applewhite.
Synergetics 2: Explorations in the Geometry of Thinking.
Macmillan, 1979. isbn:0-02-541880-7
-/
import Mathlib

namespace Fuller

/-! ## Closest-packed shells (Synergetics 222.01) -/

/-- Balls in shell `F` of the cuboctahedral packing, for `F >= 1`. -/
def shell (F : Nat) : Nat := 10 * F ^ 2 + 2

/-- The polynomial starts at twelve on positive frequencies. -/
theorem shell_one : shell 1 = 12 := by decide
/-- At frequency two the corners, edge interiors and square centres give 12 + 24 + 6. -/
theorem shell_two : shell 2 = 42 := by decide
/-- Evaluate the shell alone at frequency three, omitting the interior layers. -/
theorem shell_three : shell 3 = 92 := by decide
/-- At frequency four the next shell contributes 162 balls in the formula. -/
theorem shell_four : shell 4 = 162 := by decide

/-- ARITHMETIC. The shell count is 12 corners + 24 edge interiors of
`n + 1` balls + 8 triangle interiors of `n (n + 1) / 2` + 6 square
interiors of `(n + 1) ^ 2`, for the frequency `n + 2` cuboctahedron. -/
theorem shell_decomposition (n : Nat) :
    12 + 24 * (n + 1) + 4 * (n + 1) * n + 6 * (n + 1) ^ 2 = shell (n + 2) := by
  unfold shell; ring

/-- Nucleus plus the first `F` shells. -/
def cluster : Nat -> Nat
  | 0 => 1
  | n + 1 => cluster n + shell (n + 1)

/-- Evaluating the shell polynomial at zero gives two. The centre itself is one ball. -/
theorem shell_zero : shell 0 = 2 := by decide
/-- An empty list of shells still leaves the central ball. -/
theorem cluster_zero : cluster 0 = 1 := by decide

/-- Scale by three to avoid division. The change in the cubic is three times the added shell. -/
theorem cluster_closed_form (F : Nat) :
    3 * cluster F = 10 * F ^ 3 + 15 * F ^ 2 + 11 * F + 3 := by
  induction F with
  | zero => simp [cluster]
  | succ n ih =>
    simp only [cluster, shell]
    rw [mul_add, ih]
    ring

/-- The first three shells together hold 146 balls. This excludes the central ball. -/
theorem three_shells : shell 1 + shell 2 + shell 3 = 146 := by decide
/-- The central ball accounts for the difference between 146 and 147. -/
theorem cluster_three : cluster 3 = 147 := by decide

/-! ## Module arithmetic (Synergetics 955.40, 955.41 and 974.02) -/

/-- ARITHMETIC. 480 = 144 + 336 and 336 = 12 x 28. The text read has 366. -/
theorem ve_split : 144 + 336 = 480 := by decide
/-- The larger remainder in section 974.02 overshoots the given total by thirty. -/
theorem ve_printed_excess : 144 + 366 = 480 + 30 := by decide
/-- Twelve groups of 28 account for the remainder obtained by subtraction. -/
theorem ve_outer_pieces : 12 * 28 = 336 := by decide
/-- Twelve partial domains and one whole domain give ten thirds. -/
theorem ve_domains : (12 : Rat) * (7 / 36) + 1 = 10 / 3 := by norm_num
/-- Multiplying by 144 recovers the module count. -/
theorem ve_domains_modules : (144 : Rat) * (10 / 3) = 480 := by norm_num

/-- ARITHMETIC. Completing the 12 outer domains takes 1392 more modules.
1872 is the total for all 13 domains. -/
theorem outer_domains_increment : 336 + 1392 = 12 * 144 := by decide
/-- Completing all twelve outer domains leaves thirteen whole domains including the centre. -/
theorem thirteen_domains : 13 * 144 = 1872 := by decide

/-- PRINTED. The frequency-2 entry is 26 2/3 domains; the printed
26 1/9 is short by 5/9. -/
theorem f2_domains : (3840 : Rat) / 144 = 80 / 3 := by norm_num
/-- Compare the exact quotient with the reading of Table 955.41, row eight. Table 955.40 gives the divisor 144. -/
theorem f2_domains_printed_short : (3840 : Rat) / 144 - (26 + 1 / 9) = 5 / 9 := by norm_num

/-! ## The 201-ball tetrakaidecahedron (Synergetics 942; ledger syn1_10-C18)

Lattice: integer points with even coordinate sum, unit edge sqrt 2.
The solid is  |x| + |y| + |z| <= 6  and  max(|x|, |y|, |z|) <= 4,
a truncated octahedron of edge 2 centred on a ball.
Tetrahedral cells sit at the centres of the unit cubes; in doubled
coordinates these are the points with all coordinates odd.
Octahedral cells sit at the integer points with odd coordinate sum. -/

/-- Count successful ordered triples from a list. Repeated entries would count with multiplicity. -/
def gridCount (l : List Int) (p : Int -> Int -> Int -> Bool) : Nat :=
  (l.flatMap fun x => l.flatMap fun y => l.map fun z => p x y z).count true

/-- Sum of the three absolute coordinate values. -/
def taxi (x y z : Int) : Nat := x.natAbs + y.natAbs + z.natAbs
/-- Largest absolute coordinate, used to test the square face bounds. -/
def big (x y z : Int) : Nat := max x.natAbs (max y.natAbs z.natAbs)
/-- Select the parity class containing the origin. -/
def evenSum (x y z : Int) : Bool := (x + y + z) % 2 == 0

/-- The nine integer coordinates between the two opposite square faces, inclusive. -/
def unitRange : List Int := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
/-- In doubled units, the eight odd coordinates represent half-integers inside the box. -/
def oddDoubled : List Int := [-7, -5, -3, -1, 1, 3, 5, 7]

/-- Impose parity and both closed bounds, retaining boundary lattice points. -/
def tkBalls : Nat :=
  gridCount unitRange fun x y z =>
    evenSum x y z && decide (taxi x y z <= 6) && decide (big x y z <= 4)

/-- Tetrahedral cells whose centre lies inside (doubled coordinates).
For this solid, centre inside is the same as cell inside: reflect the
unit cube into the positive octant with lower corner (i, j, k) and
n = i + j + k. The centre has taxicab norm n + 3/2 and the farthest
corner of the cell has n + 2 (n even) or n + 3 (n odd), so centre
below 6 means n <= 4, which means every corner is at most 6. This is
a parity accident of this solid, not a general rule. -/
def tkTetra : Nat :=
  gridCount oddDoubled fun x y z => decide (taxi x y z < 12)

/-- Octahedral cells wholly inside. -/
def tkOcta : Nat :=
  gridCount unitRange fun x y z =>
    !evenSum x y z && decide (taxi x y z < 6) && decide (big x y z < 4)

/-- Octahedral cells cut in half by a square face. -/
def tkHalfOcta : Nat :=
  gridCount unitRange fun x y z =>
    !evenSum x y z && decide (taxi x y z <= 6) && decide (big x y z = 4)

/-- COUNT. -/
theorem tk_balls : tkBalls = 201 := by decide +kernel
/-- COUNT. The odd doubled coordinates give 256 centres satisfying the strict test. -/
theorem tk_tetra : tkTetra = 256 := by decide +kernel
/-- COUNT. Both bounds are strict for these 116 odd-sum centres. -/
theorem tk_octa : tkOcta = 116 := by decide +kernel
/-- COUNT. Requiring the largest absolute coordinate to equal four selects 24 boundary centres. -/
theorem tk_half_octa : tkHalfOcta = 24 := by decide +kernel

/-- Volume in tetrahedron units: tetrahedron 1, octahedron 4, half 2. -/
theorem tk_volume : tkTetra + 4 * tkOcta + 2 * tkHalfOcta = 768 := by decide +kernel

/-- Fuller's rule: a tetrahedron is 24 A modules, an octahedron is
48 A + 48 B, and a half octahedron is taken as 24 A + 24 B. -/
def modulesA (tet oct half : Nat) : Nat := 24 * tet + 48 * oct + 24 * half
/-- In this accounting tetrahedra supply no B modules. Each half cell supplies 24. -/
def modulesB (oct half : Nat) : Nat := 48 * oct + 24 * half

/-- Apply the A weights to the three computed counts. -/
theorem tk_modules_A : modulesA tkTetra tkOcta tkHalfOcta = 12288 := by decide +kernel
/-- Apply the B weights to the octahedral and half-cell counts. -/
theorem tk_modules_B : modulesB tkOcta tkHalfOcta = 6144 := by decide +kernel

/-- PRINTED. The book gives 12,672 A and 5,760 B: same total, 384
modules moved from B to A. -/
theorem tk_printed_same_total :
    12672 + 5760 = modulesA tkTetra tkOcta tkHalfOcta + modulesB tkOcta tkHalfOcta := by
  decide +kernel
/-- The A total in section 942.73 exceeds the weighted count by 384. -/
theorem tk_printed_A_excess : 12672 = modulesA tkTetra tkOcta tkHalfOcta + 384 := by
  decide +kernel
/-- The opposite discrepancy in B cancels the difference in A. -/
theorem tk_printed_B_short : 5760 + 384 = modulesB tkOcta tkHalfOcta := by decide +kernel

/-! ## The synergetics constant (Synergetics 982; ledger syn1_11-C7) -/

/-- Squaring the conversion factor removes the radical. -/
theorem syn_const_sq : (3 * Real.sqrt 2 / 4) ^ 2 = 9 / 8 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (3 * Real.sqrt 2 / 4) ^ 2 = 9 * Real.sqrt 2 ^ 2 / 16 := by ring
  rw [e, h]; norm_num

/-- Reduce the cube to a rational multiple of the square root of two. -/
theorem syn_const_cube : (3 * Real.sqrt 2 / 4) ^ 3 = 27 * Real.sqrt 2 / 32 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (3 * Real.sqrt 2 / 4) ^ 3 = 27 * (Real.sqrt 2 ^ 2 * Real.sqrt 2) / 64 := by ring
  rw [e, h]; ring

/-- PRINTED. The cube exceeds 1.193. See the later value in Table 986.209. -/
theorem syn_const_cube_lower : (1.193 : Real) < (3 * Real.sqrt 2 / 4) ^ 3 := by
  rw [syn_const_cube]
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : (0 : Real) <= Real.sqrt 2 := Real.sqrt_nonneg 2
  by_contra hc
  push_neg at hc
  nlinarith [h, hn, hc]

/-- The strict upper bound puts the exact value below the next rounding midpoint. -/
theorem syn_const_cube_upper : (3 * Real.sqrt 2 / 4) ^ 3 < (1.1935 : Real) := by
  rw [syn_const_cube]
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : (0 : Real) <= Real.sqrt 2 := Real.sqrt_nonneg 2
  by_contra hc
  push_neg at hc
  nlinarith [h, hn, hc]

/-! ## The 1238 product (ledger syn1_16-C26) -/

/-- Take the fifteen prime powers through 47 in the displayed product of section 1238.52. -/
def trigProduct : Nat :=
  2 ^ 12 * 3 ^ 8 * 5 ^ 6 * 7 ^ 6 * 11 ^ 6 * 13 ^ 6 * 17 ^ 4 * 19 ^ 3 * 23 ^ 3 * 29 ^ 3
    * 31 ^ 3 * 37 ^ 3 * 41 ^ 3 * 43 ^ 3 * 47 ^ 3

/-- Evaluate the product directly so the decimal comparison does not depend on group breaks. -/
theorem trig_product_value :
    trigProduct
      = 61649453508684924805188274949006996185494278981335170252273660864000000 := by
  decide +kernel

/-- The product has 71 digits. The 1997 digital display omits two digits from the 1979 text. -/
theorem trig_product_71_digits : 10 ^ 70 <= trigProduct /\ trigProduct < 10 ^ 71 := by
  decide +kernel

/-! ## Jitterbug volume (compare the contraction in Synergetics 938.13)

FORMULA. Twelve corners at the signed cyclic arrangements of
(0, 1, r), scaled so the eight triangles keep unit edges. The volume of
the convex hull, in units of the unit tetrahedron, is the function
below for `r >= 0`. The two branches (`r <= 1` and `r >= 1`) are mirror
images of the same motion: `r = 1` is the vector equilibrium, the
regular icosahedron sits at the golden ratio and at its reciprocal,
and the octahedron is reached at `r = 0` and in the limit of large `r`.
-/

/-- Evaluate the proposed formula using the larger of the two branch terms. -/
noncomputable def jitterbugVolume (r : Real) : Real :=
  4 * (1 + 3 * max r (r ^ 2) + r ^ 3) / (Real.sqrt (1 - r + r ^ 2)) ^ 3

/-- At parameter one the two branch terms coincide. -/
theorem jitterbug_ve : jitterbugVolume 1 = 20 := by
  unfold jitterbugVolume
  have h : (1 : Real) - 1 + 1 ^ 2 = 1 ^ 2 := by norm_num
  rw [max_eq_right (by norm_num), h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- At zero the numerator is four and the denominator is one. -/
theorem jitterbug_octahedron : jitterbugVolume 0 = 4 := by
  unfold jitterbugVolume
  have h : (1 : Real) - 0 + 0 ^ 2 = 1 ^ 2 := by norm_num
  rw [max_eq_right (by norm_num), h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The two branches agree under `r -> 1 / r`. -/
theorem jitterbug_reciprocal (r : Real) (hr : 0 < r) :
    jitterbugVolume (1 / r) = jitterbugVolume r := by
  unfold jitterbugVolume
  have hr' := ne_of_gt hr
  have hD : 0 < 1 - r + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have hs0 : 0 < Real.sqrt (1 - r + r ^ 2) := Real.sqrt_pos.mpr hD
  have hs2 : Real.sqrt (1 - r + r ^ 2) ^ 2 = 1 - r + r ^ 2 := Real.sq_sqrt (le_of_lt hD)
  have e : 1 - 1 / r + (1 / r) ^ 2 = (Real.sqrt (1 - r + r ^ 2) / r) ^ 2 := by
    rw [div_pow (Real.sqrt (1 - r + r ^ 2)) r 2, hs2]
    field_simp
    ring
  rw [e, Real.sqrt_sq (le_of_lt (div_pos hs0 hr))]
  have hx : 1 / r * r = 1 := by field_simp
  have hxpos : 0 < 1 / r := by positivity
  rcases le_total r 1 with h | h
  . have h1 : 1 <= 1 / r := by
      nlinarith [mul_nonneg (le_of_lt hxpos) (sub_nonneg.mpr h)]
    have m1 : max (1 / r) ((1 / r) ^ 2) = (1 / r) ^ 2 :=
      max_eq_right (by nlinarith [mul_nonneg (le_of_lt hxpos) (sub_nonneg.mpr h1)])
    have m2 : max r (r ^ 2) = r :=
      max_eq_left (by nlinarith [mul_nonneg (le_of_lt hr) (sub_nonneg.mpr h)])
    rw [m1, m2]
    field_simp
    ring
  . have h1 : 1 / r <= 1 := by
      nlinarith [mul_nonneg (le_of_lt hxpos) (sub_nonneg.mpr h)]
    have m1 : max (1 / r) ((1 / r) ^ 2) = 1 / r :=
      max_eq_left (by nlinarith [mul_nonneg (le_of_lt hxpos) (sub_nonneg.mpr h1)])
    have m2 : max r (r ^ 2) = r ^ 2 :=
      max_eq_right (by nlinarith [mul_nonneg (le_of_lt hr) (sub_nonneg.mpr h)])
    rw [m1, m2]
    field_simp
    ring

/-- The golden ratio, written out to keep the file self-contained. -/
noncomputable def phi : Real := (1 + Real.sqrt 5) / 2

/-- Reduce powers of the positive golden ratio with its quadratic equation. -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi
  linear_combination (1 / 4) * h5

/-- The regular icosahedron has volume 5 sqrt 2 phi^2, about 18.5123. -/
theorem jitterbug_icosahedron : jitterbugVolume phi = 5 * Real.sqrt 2 * phi ^ 2 := by
  have hphi := phi_sq
  have hD : 1 - phi + phi ^ 2 = 2 := by linarith
  have hm : max phi (phi ^ 2) = phi ^ 2 := max_eq_right (by linarith)
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 2 * Real.sqrt 2 ^ 3 = 4 := by
    have e : Real.sqrt 2 * Real.sqrt 2 ^ 3 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
    rw [e, hs]; norm_num
  unfold jitterbugVolume
  rw [hD, hm, div_eq_iff (by positivity)]
  linear_combination (4 * phi - 4) * hphi - 5 * phi ^ 2 * h4

/-- A witness: at r = 96/85, between the vector equilibrium and the
icosahedron, the enclosed volume is above 20. (That it rises from the
very start, with right derivative 6 at r = 1, was checked outside Lean.) -/
theorem jitterbug_rises : 20 < jitterbugVolume (96 / 85) := by
  unfold jitterbugVolume
  have h : (1 : Real) - 96 / 85 + (96 / 85) ^ 2 = (91 / 85) ^ 2 := by norm_num
  rw [max_eq_right (by norm_num), h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Just short of the icosahedron it is back below 20. -/
theorem jitterbug_falls : jitterbugVolume (8 / 5) < 20 := by
  unfold jitterbugVolume
  have h : (1 : Real) - 8 / 5 + (8 / 5) ^ 2 = (7 / 5) ^ 2 := by norm_num
  rw [max_eq_right (by norm_num), h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For this formula, the value rises above 20 after `r = 1` and falls
below 20 by `r = 8/5`. This disproves steady decrease on that interval. -/
theorem jitterbug_volume_not_antitone :
    Not (AntitoneOn jitterbugVolume (Set.Icc 1 (8 / 5))) := by
  intro h
  have t := h (Set.mem_Icc.mpr (And.intro (by norm_num) (by norm_num)))
    (Set.mem_Icc.mpr (And.intro (by norm_num) (by norm_num)))
    (show (1 : Real) <= 96 / 85 by norm_num)
  have a := jitterbug_rises
  have b := jitterbug_ve
  linarith

/-- Compare the end values. The value at eight fifths is below the value at one. -/
theorem jitterbug_volume_not_monotone :
    Not (MonotoneOn jitterbugVolume (Set.Icc 1 (8 / 5))) := by
  intro h
  have t := h (Set.mem_Icc.mpr (And.intro (by norm_num) (by norm_num)))
    (Set.mem_Icc.mpr (And.intro (by norm_num) (by norm_num)))
    (show (1 : Real) <= 8 / 5 by norm_num)
  have a := jitterbug_falls
  have b := jitterbug_ve
  linarith

end Fuller
