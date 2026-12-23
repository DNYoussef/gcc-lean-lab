import CrossMath.Rigidity

/-!
# A verified rank certificate along a family of twelve-joint frames

Put t = (x+1)/2. Use coordinates twice (0,±1,±t) and their cyclic
permutations. The 24 bars on the eight triangular faces are followed by
six braces. At t = 1 the braces cross the six squares. At t = φ all 30
bars are edges of the regular icosahedron.

Six extra velocity equations fix a rigid motion. Forward elimination from h36 through
h148 combines pairs of earlier equations and cancels nonzero factors where needed.
Back substitution uses these rows and the pins. For instance, z34 uses h143, z11 and z29.
The proof checks the elimination order found by an external search.

For t between one half and one, halving the coordinates gives the nonconvex framework in
[Izmestiev2017], Example 2.16. The excluded endpoint t equal to one half is Jessen's
infinitesimally flexible icosahedron. At t equal to one the braced cuboctahedron falls under the
convex boundary result [IzmestievSchlenker2007], Theorem 1.10.

Here `pinned` uses all thirty bars and six specified zero velocity coordinates. It proves that
every remaining velocity vanishes for positive x. The argument checks the displayed row
combinations directly and does not assume convexity. The shorter list `unbraced` omits the six
braces.

References
[Izmestiev2017] I. Izmestiev, Statics and kinematics of frameworks in Euclidean and
non-Euclidean geometry, preprint, 2017, arXiv:1707.02172.
[IzmestievSchlenker2007] I. Izmestiev and J.-M. Schlenker, On the infinitesimal rigidity of
polyhedra with vertices in convex position, preprint v1, 2007, arXiv:0711.1981.
-/
noncomputable section
namespace CrossMath.Struts
open Rigidity LinearMap Module

/-- Place twelve labeled joints at the corners of three cyclically related rectangles.
At x = -1 each rectangle collapses to a segment. The rigidity theorem assumes x > 0. -/
def frame (x : ℝ) : Sites 12 3 :=
  ![
    ![0,2,(x+1)], ![0,2,-(x+1)], ![0,-2,(x+1)],
    ![0,-2,-(x+1)], ![2,(x+1),0], ![2,-(x+1),0],
    ![-2,(x+1),0], ![-2,-(x+1),0], ![(x+1),0,2],
    ![(x+1),0,-2], ![-(x+1),0,2], ![-(x+1),0,-2]]

/-- List the twenty-four triangle edges first and then two opposite sides of each rectangle. -/
def bars : Bars 12 30 :=
  ![
    (0,4), (1,4), (2,5), (3,5), (0,6), (1,6),
    (2,7), (3,7), (4,8), (4,9), (5,8), (5,9),
    (6,10), (6,11), (7,10), (7,11), (0,8), (1,9),
    (2,8), (3,9), (0,10), (1,11), (2,10), (3,11),
    (0,2), (1,3), (4,6), (5,7), (8,9), (10,11)]

/-- Restrict the bar list to its first twenty-four entries. -/
def unbraced : Bars 12 24 := fun i => bars (Fin.castAdd 6 i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
/-- At positive x the thirty bar equations and six coordinate pins force the velocity field to
be zero. -/
theorem pinned {x : ℝ} (hx : 0 < x) (u : Sites 12 3)
    (hu : u ∈ ker (rigidity (frame x) bars))
    (h30 : u 0 0 = 0)
    (h31 : u 0 1 = 0)
    (h32 : u 0 2 = 0)
    (h33 : u 2 0 = 0)
    (h34 : u 2 2 = 0)
    (h35 : u 1 0 = 0) : u = 0 := by
  -- Turn kernel membership into one scalar equation per bar.
  rw [flex_iff] at hu
  simp only [rate, Fin.sum_univ_three] at hu
  -- The rows named r retain endpoint differences. The corresponding h rows collect
  -- coefficients.
  have r0 : (0 - 2)*(u 0 0 - u 4 0) + (2 - (x+1))*(u 0 1 - u 4 1) + ((x+1) - 0)*(u 0 2 - u 4 2) = 0 := hu 0
  have h0 : (-2)*u 0 0 + (1 - x)*u 0 1 + (x + 1)*u 0 2 + (2)*u 4 0 + (x - 1)*u 4 1 + (-x - 1)*u 4 2 = 0 := by
    linear_combination r0
  have r1 : (0 - 2)*(u 1 0 - u 4 0) + (2 - (x+1))*(u 1 1 - u 4 1) + (-(x+1) - 0)*(u 1 2 - u 4 2) = 0 := hu 1
  have h1 : (-2)*u 1 0 + (1 - x)*u 1 1 + (-x - 1)*u 1 2 + (2)*u 4 0 + (x - 1)*u 4 1 + (x + 1)*u 4 2 = 0 := by
    linear_combination r1
  have r2 : (0 - 2)*(u 2 0 - u 5 0) + (-2 - -(x+1))*(u 2 1 - u 5 1) + ((x+1) - 0)*(u 2 2 - u 5 2) = 0 := hu 2
  have h2 : (-2)*u 2 0 + (x - 1)*u 2 1 + (x + 1)*u 2 2 + (2)*u 5 0 + (1 - x)*u 5 1 + (-x - 1)*u 5 2 = 0 := by
    linear_combination r2
  have r3 : (0 - 2)*(u 3 0 - u 5 0) + (-2 - -(x+1))*(u 3 1 - u 5 1) + (-(x+1) - 0)*(u 3 2 - u 5 2) = 0 := hu 3
  have h3 : (-2)*u 3 0 + (x - 1)*u 3 1 + (-x - 1)*u 3 2 + (2)*u 5 0 + (1 - x)*u 5 1 + (x + 1)*u 5 2 = 0 := by
    linear_combination r3
  have r4 : (0 - -2)*(u 0 0 - u 6 0) + (2 - (x+1))*(u 0 1 - u 6 1) + ((x+1) - 0)*(u 0 2 - u 6 2) = 0 := hu 4
  have h4 : (2)*u 0 0 + (1 - x)*u 0 1 + (x + 1)*u 0 2 + (-2)*u 6 0 + (x - 1)*u 6 1 + (-x - 1)*u 6 2 = 0 := by
    linear_combination r4
  have r5 : (0 - -2)*(u 1 0 - u 6 0) + (2 - (x+1))*(u 1 1 - u 6 1) + (-(x+1) - 0)*(u 1 2 - u 6 2) = 0 := hu 5
  have h5 : (2)*u 1 0 + (1 - x)*u 1 1 + (-x - 1)*u 1 2 + (-2)*u 6 0 + (x - 1)*u 6 1 + (x + 1)*u 6 2 = 0 := by
    linear_combination r5
  have r6 : (0 - -2)*(u 2 0 - u 7 0) + (-2 - -(x+1))*(u 2 1 - u 7 1) + ((x+1) - 0)*(u 2 2 - u 7 2) = 0 := hu 6
  have h6 : (2)*u 2 0 + (x - 1)*u 2 1 + (x + 1)*u 2 2 + (-2)*u 7 0 + (1 - x)*u 7 1 + (-x - 1)*u 7 2 = 0 := by
    linear_combination r6
  have r7 : (0 - -2)*(u 3 0 - u 7 0) + (-2 - -(x+1))*(u 3 1 - u 7 1) + (-(x+1) - 0)*(u 3 2 - u 7 2) = 0 := hu 7
  have h7 : (2)*u 3 0 + (x - 1)*u 3 1 + (-x - 1)*u 3 2 + (-2)*u 7 0 + (1 - x)*u 7 1 + (x + 1)*u 7 2 = 0 := by
    linear_combination r7
  have r8 : (2 - (x+1))*(u 4 0 - u 8 0) + ((x+1) - 0)*(u 4 1 - u 8 1) + (0 - 2)*(u 4 2 - u 8 2) = 0 := hu 8
  have h8 : (1 - x)*u 4 0 + (x + 1)*u 4 1 + (-2)*u 4 2 + (x - 1)*u 8 0 + (-x - 1)*u 8 1 + (2)*u 8 2 = 0 := by
    linear_combination r8
  have r9 : (2 - (x+1))*(u 4 0 - u 9 0) + ((x+1) - 0)*(u 4 1 - u 9 1) + (0 - -2)*(u 4 2 - u 9 2) = 0 := hu 9
  have h9 : (1 - x)*u 4 0 + (x + 1)*u 4 1 + (2)*u 4 2 + (x - 1)*u 9 0 + (-x - 1)*u 9 1 + (-2)*u 9 2 = 0 := by
    linear_combination r9
  have r10 : (2 - (x+1))*(u 5 0 - u 8 0) + (-(x+1) - 0)*(u 5 1 - u 8 1) + (0 - 2)*(u 5 2 - u 8 2) = 0 := hu 10
  have h10 : (1 - x)*u 5 0 + (-x - 1)*u 5 1 + (-2)*u 5 2 + (x - 1)*u 8 0 + (x + 1)*u 8 1 + (2)*u 8 2 = 0 := by
    linear_combination r10
  have r11 : (2 - (x+1))*(u 5 0 - u 9 0) + (-(x+1) - 0)*(u 5 1 - u 9 1) + (0 - -2)*(u 5 2 - u 9 2) = 0 := hu 11
  have h11 : (1 - x)*u 5 0 + (-x - 1)*u 5 1 + (2)*u 5 2 + (x - 1)*u 9 0 + (x + 1)*u 9 1 + (-2)*u 9 2 = 0 := by
    linear_combination r11
  have r12 : (-2 - -(x+1))*(u 6 0 - u 10 0) + ((x+1) - 0)*(u 6 1 - u 10 1) + (0 - 2)*(u 6 2 - u 10 2) = 0 := hu 12
  have h12 : (x - 1)*u 6 0 + (x + 1)*u 6 1 + (-2)*u 6 2 + (1 - x)*u 10 0 + (-x - 1)*u 10 1 + (2)*u 10 2 = 0 := by
    linear_combination r12
  have r13 : (-2 - -(x+1))*(u 6 0 - u 11 0) + ((x+1) - 0)*(u 6 1 - u 11 1) + (0 - -2)*(u 6 2 - u 11 2) = 0 := hu 13
  have h13 : (x - 1)*u 6 0 + (x + 1)*u 6 1 + (2)*u 6 2 + (1 - x)*u 11 0 + (-x - 1)*u 11 1 + (-2)*u 11 2 = 0 := by
    linear_combination r13
  have r14 : (-2 - -(x+1))*(u 7 0 - u 10 0) + (-(x+1) - 0)*(u 7 1 - u 10 1) + (0 - 2)*(u 7 2 - u 10 2) = 0 := hu 14
  have h14 : (x - 1)*u 7 0 + (-x - 1)*u 7 1 + (-2)*u 7 2 + (1 - x)*u 10 0 + (x + 1)*u 10 1 + (2)*u 10 2 = 0 := by
    linear_combination r14
  have r15 : (-2 - -(x+1))*(u 7 0 - u 11 0) + (-(x+1) - 0)*(u 7 1 - u 11 1) + (0 - -2)*(u 7 2 - u 11 2) = 0 := hu 15
  have h15 : (x - 1)*u 7 0 + (-x - 1)*u 7 1 + (2)*u 7 2 + (1 - x)*u 11 0 + (x + 1)*u 11 1 + (-2)*u 11 2 = 0 := by
    linear_combination r15
  have r16 : (0 - (x+1))*(u 0 0 - u 8 0) + (2 - 0)*(u 0 1 - u 8 1) + ((x+1) - 2)*(u 0 2 - u 8 2) = 0 := hu 16
  have h16 : (-x - 1)*u 0 0 + (2)*u 0 1 + (x - 1)*u 0 2 + (x + 1)*u 8 0 + (-2)*u 8 1 + (1 - x)*u 8 2 = 0 := by
    linear_combination r16
  have r17 : (0 - (x+1))*(u 1 0 - u 9 0) + (2 - 0)*(u 1 1 - u 9 1) + (-(x+1) - -2)*(u 1 2 - u 9 2) = 0 := hu 17
  have h17 : (-x - 1)*u 1 0 + (2)*u 1 1 + (1 - x)*u 1 2 + (x + 1)*u 9 0 + (-2)*u 9 1 + (x - 1)*u 9 2 = 0 := by
    linear_combination r17
  have r18 : (0 - (x+1))*(u 2 0 - u 8 0) + (-2 - 0)*(u 2 1 - u 8 1) + ((x+1) - 2)*(u 2 2 - u 8 2) = 0 := hu 18
  have h18 : (-x - 1)*u 2 0 + (-2)*u 2 1 + (x - 1)*u 2 2 + (x + 1)*u 8 0 + (2)*u 8 1 + (1 - x)*u 8 2 = 0 := by
    linear_combination r18
  have r19 : (0 - (x+1))*(u 3 0 - u 9 0) + (-2 - 0)*(u 3 1 - u 9 1) + (-(x+1) - -2)*(u 3 2 - u 9 2) = 0 := hu 19
  have h19 : (-x - 1)*u 3 0 + (-2)*u 3 1 + (1 - x)*u 3 2 + (x + 1)*u 9 0 + (2)*u 9 1 + (x - 1)*u 9 2 = 0 := by
    linear_combination r19
  have r20 : (0 - -(x+1))*(u 0 0 - u 10 0) + (2 - 0)*(u 0 1 - u 10 1) + ((x+1) - 2)*(u 0 2 - u 10 2) = 0 := hu 20
  have h20 : (x + 1)*u 0 0 + (2)*u 0 1 + (x - 1)*u 0 2 + (-x - 1)*u 10 0 + (-2)*u 10 1 + (1 - x)*u 10 2 = 0 := by
    linear_combination r20
  have r21 : (0 - -(x+1))*(u 1 0 - u 11 0) + (2 - 0)*(u 1 1 - u 11 1) + (-(x+1) - -2)*(u 1 2 - u 11 2) = 0 := hu 21
  have h21 : (x + 1)*u 1 0 + (2)*u 1 1 + (1 - x)*u 1 2 + (-x - 1)*u 11 0 + (-2)*u 11 1 + (x - 1)*u 11 2 = 0 := by
    linear_combination r21
  have r22 : (0 - -(x+1))*(u 2 0 - u 10 0) + (-2 - 0)*(u 2 1 - u 10 1) + ((x+1) - 2)*(u 2 2 - u 10 2) = 0 := hu 22
  have h22 : (x + 1)*u 2 0 + (-2)*u 2 1 + (x - 1)*u 2 2 + (-x - 1)*u 10 0 + (2)*u 10 1 + (1 - x)*u 10 2 = 0 := by
    linear_combination r22
  have r23 : (0 - -(x+1))*(u 3 0 - u 11 0) + (-2 - 0)*(u 3 1 - u 11 1) + (-(x+1) - -2)*(u 3 2 - u 11 2) = 0 := hu 23
  have h23 : (x + 1)*u 3 0 + (-2)*u 3 1 + (1 - x)*u 3 2 + (-x - 1)*u 11 0 + (2)*u 11 1 + (x - 1)*u 11 2 = 0 := by
    linear_combination r23
  -- Each brace runs along a coordinate axis. Cancelling its length four equates two velocities
  -- in that direction.
  have r24 : (0 - 0)*(u 0 0 - u 2 0) + (2 - -2)*(u 0 1 - u 2 1) + ((x+1) - (x+1))*(u 0 2 - u 2 2) = 0 := hu 24
  have h24 : (1)*u 0 1 + (-1)*u 2 1 = 0 := by
    apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination r24
  have r25 : (0 - 0)*(u 1 0 - u 3 0) + (2 - -2)*(u 1 1 - u 3 1) + (-(x+1) - -(x+1))*(u 1 2 - u 3 2) = 0 := hu 25
  have h25 : (1)*u 1 1 + (-1)*u 3 1 = 0 := by
    apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination r25
  have r26 : (2 - -2)*(u 4 0 - u 6 0) + ((x+1) - (x+1))*(u 4 1 - u 6 1) + (0 - 0)*(u 4 2 - u 6 2) = 0 := hu 26
  have h26 : (1)*u 4 0 + (-1)*u 6 0 = 0 := by
    apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination r26
  have r27 : (2 - -2)*(u 5 0 - u 7 0) + (-(x+1) - -(x+1))*(u 5 1 - u 7 1) + (0 - 0)*(u 5 2 - u 7 2) = 0 := hu 27
  have h27 : (1)*u 5 0 + (-1)*u 7 0 = 0 := by
    apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination r27
  have r28 : ((x+1) - (x+1))*(u 8 0 - u 9 0) + (0 - 0)*(u 8 1 - u 9 1) + (2 - -2)*(u 8 2 - u 9 2) = 0 := hu 28
  have h28 : (1)*u 8 2 + (-1)*u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination r28
  have r29 : (-(x+1) - -(x+1))*(u 10 0 - u 11 0) + (0 - 0)*(u 10 1 - u 11 1) + (2 - -2)*(u 10 2 - u 11 2) = 0 := hu 29
  have h29 : (1)*u 10 2 + (-1)*u 11 2 = 0 := by
    apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination r29
  -- The six pins occupy rows thirty through thirty-five. Use them to eliminate the prescribed
  -- components from the other rows.
  have h36 : (-2)*u 2 0 + (x - 1)*u 2 1 + (2)*u 5 0 + (1 - x)*u 5 1 + (-x - 1)*u 5 2 = 0 := by
    linear_combination (1) * h2 + (-x - 1) * h34
  have h37 : (2)*u 2 0 + (x - 1)*u 2 1 + (-2)*u 7 0 + (1 - x)*u 7 1 + (-x - 1)*u 7 2 = 0 := by
    linear_combination (1) * h6 + (-x - 1) * h34
  have h38 : (-x - 1)*u 2 0 + (-2)*u 2 1 + (x + 1)*u 8 0 + (2)*u 8 1 + (1 - x)*u 8 2 = 0 := by
    linear_combination (1) * h18 + (1 - x) * h34
  have h39 : (x + 1)*u 2 0 + (-2)*u 2 1 + (-x - 1)*u 10 0 + (2)*u 10 1 + (1 - x)*u 10 2 = 0 := by
    linear_combination (1) * h22 + (1 - x) * h34
  have h40 : (x - 1)*u 2 1 + (2)*u 5 0 + (1 - x)*u 5 1 + (-x - 1)*u 5 2 = 0 := by
    linear_combination (1) * h36 + (2) * h33
  have h41 : (x - 1)*u 2 1 + (-2)*u 7 0 + (1 - x)*u 7 1 + (-x - 1)*u 7 2 = 0 := by
    linear_combination (1) * h37 + (-2) * h33
  have h42 : (-2)*u 2 1 + (x + 1)*u 8 0 + (2)*u 8 1 + (1 - x)*u 8 2 = 0 := by
    linear_combination (1) * h38 + (x + 1) * h33
  have h43 : (-2)*u 2 1 + (-x - 1)*u 10 0 + (2)*u 10 1 + (1 - x)*u 10 2 = 0 := by
    linear_combination (1) * h39 + (-x - 1) * h33
  have h44 : (1 - x)*u 1 1 + (-x - 1)*u 1 2 + (2)*u 4 0 + (x - 1)*u 4 1 + (x + 1)*u 4 2 = 0 := by
    linear_combination (1) * h1 + (2) * h35
  have h45 : (1 - x)*u 1 1 + (-x - 1)*u 1 2 + (-2)*u 6 0 + (x - 1)*u 6 1 + (x + 1)*u 6 2 = 0 := by
    linear_combination (1) * h5 + (-2) * h35
  have h46 : (2)*u 1 1 + (1 - x)*u 1 2 + (x + 1)*u 9 0 + (-2)*u 9 1 + (x - 1)*u 9 2 = 0 := by
    linear_combination (1) * h17 + (x + 1) * h35
  have h47 : (2)*u 1 1 + (1 - x)*u 1 2 + (-x - 1)*u 11 0 + (-2)*u 11 1 + (x - 1)*u 11 2 = 0 := by
    linear_combination (1) * h21 + (-x - 1) * h35
  have h48 : (-2)*u 0 0 + (1 - x)*u 0 1 + (2)*u 4 0 + (x - 1)*u 4 1 + (-x - 1)*u 4 2 = 0 := by
    linear_combination (1) * h0 + (-x - 1) * h32
  have h49 : (2)*u 0 0 + (1 - x)*u 0 1 + (-2)*u 6 0 + (x - 1)*u 6 1 + (-x - 1)*u 6 2 = 0 := by
    linear_combination (1) * h4 + (-x - 1) * h32
  have h50 : (-x - 1)*u 0 0 + (2)*u 0 1 + (x + 1)*u 8 0 + (-2)*u 8 1 + (1 - x)*u 8 2 = 0 := by
    linear_combination (1) * h16 + (1 - x) * h32
  have h51 : (x + 1)*u 0 0 + (2)*u 0 1 + (-x - 1)*u 10 0 + (-2)*u 10 1 + (1 - x)*u 10 2 = 0 := by
    linear_combination (1) * h20 + (1 - x) * h32
  have h52 : (1 - x)*u 0 1 + (2)*u 4 0 + (x - 1)*u 4 1 + (-x - 1)*u 4 2 = 0 := by
    linear_combination (1) * h48 + (2) * h30
  have h53 : (1 - x)*u 0 1 + (-2)*u 6 0 + (x - 1)*u 6 1 + (-x - 1)*u 6 2 = 0 := by
    linear_combination (1) * h49 + (-2) * h30
  have h54 : (2)*u 0 1 + (x + 1)*u 8 0 + (-2)*u 8 1 + (1 - x)*u 8 2 = 0 := by
    linear_combination (1) * h50 + (x + 1) * h30
  have h55 : (2)*u 0 1 + (-x - 1)*u 10 0 + (-2)*u 10 1 + (1 - x)*u 10 2 = 0 := by
    linear_combination (1) * h51 + (-x - 1) * h30
  -- The first brace transfers the pinned second coordinate at joint zero to joint two.
  have h56 : (-1)*u 2 1 = 0 := by
    linear_combination (1) * h24 + (-1) * h31
  -- With those joints fixed, their incident rows constrain their neighbors directly.
  have h57 : (2)*u 4 0 + (x - 1)*u 4 1 + (-x - 1)*u 4 2 = 0 := by
    linear_combination (1) * h52 + (x - 1) * h31
  have h58 : (-2)*u 6 0 + (x - 1)*u 6 1 + (-x - 1)*u 6 2 = 0 := by
    linear_combination (1) * h53 + (x - 1) * h31
  have h59 : (x + 1)*u 8 0 + (-2)*u 8 1 + (1 - x)*u 8 2 = 0 := by
    linear_combination (1) * h54 + (-2) * h31
  have h60 : (-x - 1)*u 10 0 + (-2)*u 10 1 + (1 - x)*u 10 2 = 0 := by
    linear_combination (1) * h55 + (-2) * h31
  have h61 : (-2)*u 5 0 + (x - 1)*u 5 1 + (x + 1)*u 5 2 = 0 := by
    linear_combination (-1) * h40 + (1 - x) * h56
  have h62 : (2)*u 7 0 + (x - 1)*u 7 1 + (x + 1)*u 7 2 = 0 := by
    linear_combination (-1) * h41 + (1 - x) * h56
  have h63 : (-x - 1)*u 8 0 + (-2)*u 8 1 + (x - 1)*u 8 2 = 0 := by
    linear_combination (-1) * h42 + (2) * h56
  have h64 : (x + 1)*u 10 0 + (-2)*u 10 1 + (x - 1)*u 10 2 = 0 := by
    linear_combination (-1) * h43 + (2) * h56
  have h65 : (1 - x)*u 6 0 + (-x - 1)*u 6 1 + (-2)*u 6 2 + (2)*u 10 2 + (x - 1)*u 11 0 + (x + 1)*u 11 1 = 0 := by
    linear_combination (-1) * h13 + (2) * h29
  have h66 : (1 - x)*u 7 0 + (x + 1)*u 7 1 + (-2)*u 7 2 + (2)*u 10 2 + (x - 1)*u 11 0 + (-x - 1)*u 11 1 = 0 := by
    linear_combination (-1) * h15 + (2) * h29
  have h67 : (-x - 1)*u 3 0 + (2)*u 3 1 + (x - 1)*u 3 2 + (1 - x)*u 10 2 + (x + 1)*u 11 0 + (-2)*u 11 1 = 0 := by
    linear_combination (-1) * h23 + (1 - x) * h29
  have h68 : (-2)*u 1 1 + (x - 1)*u 1 2 + (1 - x)*u 10 2 + (x + 1)*u 11 0 + (2)*u 11 1 = 0 := by
    linear_combination (-1) * h47 + (1 - x) * h29
  have h69 : (-x - 1)*u 1 2 + (1 - x)*u 3 1 + (2)*u 4 0 + (x - 1)*u 4 1 + (x + 1)*u 4 2 = 0 := by
    linear_combination (1) * h44 + (x - 1) * h25
  have h70 : (-x - 1)*u 1 2 + (1 - x)*u 3 1 + (-2)*u 6 0 + (x - 1)*u 6 1 + (x + 1)*u 6 2 = 0 := by
    linear_combination (1) * h45 + (x - 1) * h25
  have h71 : (1 - x)*u 1 2 + (2)*u 3 1 + (x + 1)*u 9 0 + (-2)*u 9 1 + (x - 1)*u 9 2 = 0 := by
    linear_combination (1) * h46 + (-2) * h25
  have h72 : (x - 1)*u 1 2 + (-2)*u 3 1 + (1 - x)*u 10 2 + (x + 1)*u 11 0 + (2)*u 11 1 = 0 := by
    linear_combination (1) * h68 + (2) * h25
  have h73 : (1 - x)*u 4 0 + (x + 1)*u 4 1 + (-2)*u 4 2 + (x - 1)*u 8 0 + (-x - 1)*u 8 1 + (2)*u 9 2 = 0 := by
    linear_combination (1) * h8 + (-2) * h28
  have h74 : (1 - x)*u 5 0 + (-x - 1)*u 5 1 + (-2)*u 5 2 + (x - 1)*u 8 0 + (x + 1)*u 8 1 + (2)*u 9 2 = 0 := by
    linear_combination (1) * h10 + (-2) * h28
  have h75 : (x + 1)*u 8 0 + (-2)*u 8 1 + (1 - x)*u 9 2 = 0 := by
    linear_combination (1) * h59 + (x - 1) * h28
  have h76 : (-x - 1)*u 8 0 + (-2)*u 8 1 + (x - 1)*u 9 2 = 0 := by
    linear_combination (1) * h63 + (1 - x) * h28
  have h77 : (1 - x)*u 4 0 + (-x - 1)*u 6 1 + (2)*u 6 2 + (x - 1)*u 10 0 + (x + 1)*u 10 1 + (-2)*u 10 2 = 0 := by
    linear_combination (-1) * h12 + (1 - x) * h26
  have h78 : (2)*u 4 0 + (1 - x)*u 6 1 + (x + 1)*u 6 2 = 0 := by
    linear_combination (-1) * h58 + (2) * h26
  have h79 : (x - 1)*u 4 0 + (x + 1)*u 6 1 + (2)*u 6 2 + (-2)*u 10 2 + (1 - x)*u 11 0 + (-x - 1)*u 11 1 = 0 := by
    linear_combination (-1) * h65 + (x - 1) * h26
  have h80 : (x + 1)*u 1 2 + (x - 1)*u 3 1 + (2)*u 4 0 + (1 - x)*u 6 1 + (-x - 1)*u 6 2 = 0 := by
    linear_combination (-1) * h70 + (2) * h26
  have h81 : (-2)*u 3 0 + (x - 1)*u 3 1 + (-x - 1)*u 3 2 + (1 - x)*u 5 1 + (x + 1)*u 5 2 + (2)*u 7 0 = 0 := by
    linear_combination (1) * h3 + (-2) * h27
  have h82 : (-x - 1)*u 5 1 + (2)*u 5 2 + (1 - x)*u 7 0 + (x - 1)*u 9 0 + (x + 1)*u 9 1 + (-2)*u 9 2 = 0 := by
    linear_combination (1) * h11 + (x - 1) * h27
  have h83 : (x - 1)*u 5 1 + (x + 1)*u 5 2 + (-2)*u 7 0 = 0 := by
    linear_combination (1) * h61 + (2) * h27
  have h84 : (-x - 1)*u 5 1 + (-2)*u 5 2 + (1 - x)*u 7 0 + (x - 1)*u 8 0 + (x + 1)*u 8 1 + (2)*u 9 2 = 0 := by
    linear_combination (1) * h74 + (x - 1) * h27
  have h85 : (2 - 2*x)*u 7 0 + (2*x + 2)*u 7 1 + (4)*u 7 2 + (-x^2 - 3)*u 10 0 + (-x^2 - 3)*u 10 2 = 0 := by
    linear_combination (-2) * h14 + (-x - 1) * h64
  -- This two-variable row relates the first and third coordinates at joint ten.
  have h86 : (x + 1)*u 10 0 + (x - 1)*u 10 2 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-1) * h60 + (1) * h64
  have h87 : (2*x - 2)*u 4 0 + (2*x + 2)*u 6 1 + (-4)*u 6 2 + (-x^2 - 4*x + 1)*u 10 0 + (5 - x^2)*u 10 2 = 0 := by
    linear_combination (-2) * h77 + (-x - 1) * h64
  have h88 : (1 - x^2)*u 7 0 + (x^2 + 2*x + 1)*u 7 1 + (2*x + 2)*u 7 2 + (-x^2 - 3)*u 10 2 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (x + 1) * h85 + (x^2 + 3) * h86
  have h89 : (x^2 - 1)*u 4 0 + (x^2 + 2*x + 1)*u 6 1 + (-2*x - 2)*u 6 2 + (x^2 + 3)*u 10 2 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (x + 1) * h87 + (x^2 + 4*x - 1) * h86
  have h90 : (2*x - 2)*u 4 0 + (-2*x - 2)*u 4 1 + (4)*u 4 2 + (-x^2 - 4*x + 1)*u 8 0 + (x^2 - 5)*u 9 2 = 0 := by
    linear_combination (-2) * h73 + (x + 1) * h76
  -- The analogous relation couples the first coordinate at joint eight to the last at joint
  -- nine.
  have h91 : (-x - 1)*u 8 0 + (x - 1)*u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-1) * h75 + (1) * h76
  have h92 : (2*x + 2)*u 5 1 + (4)*u 5 2 + (2*x - 2)*u 7 0 + (x^2 + 3)*u 8 0 + (-x^2 - 3)*u 9 2 = 0 := by
    linear_combination (-2) * h84 + (-x - 1) * h76
  have h93 : (1 - x^2)*u 4 0 + (x^2 + 2*x + 1)*u 4 1 + (-2*x - 2)*u 4 2 + (x^2 + 3)*u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-x - 1) * h90 + (x^2 + 4*x - 1) * h91
  have h94 : (-x^2 - 2*x - 1)*u 5 1 + (-2*x - 2)*u 5 2 + (1 - x^2)*u 7 0 + (x^2 + 3)*u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-x - 1) * h92 + (-x^2 - 3) * h91
  have h95 : (2)*u 3 0 + (x - 1)*u 3 1 + (-x - 1)*u 3 2 + (-4)*u 7 0 + (2 - 2*x)*u 7 1 = 0 := by
    linear_combination (1) * h7 + (-1) * h62
  have h96 : (5 - x^2)*u 7 0 + (x^2 + 4*x - 1)*u 7 1 + (2*x + 2)*u 10 2 + (x^2 - 1)*u 11 0 + (-x^2 - 2*x - 1)*u 11 1 = 0 := by
    linear_combination (x + 1) * h66 + (2) * h62
  have h97 : (-1)*u 7 0 + (1)*u 7 1 + (-1)*u 10 2 = 0 := by
    apply mul_left_cancel₀ (show (x^2 + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h88 + (-2) * h62
  have h98 : (2)*u 3 0 + (x - 1)*u 3 1 + (-x - 1)*u 3 2 + (-2*x - 2)*u 7 0 + (2 - 2*x)*u 10 2 = 0 := by
    linear_combination (1) * h95 + (2*x - 2) * h97
  have h99 : (4*x + 4)*u 7 0 + (x^2 + 6*x + 1)*u 10 2 + (x^2 - 1)*u 11 0 + (-x^2 - 2*x - 1)*u 11 1 = 0 := by
    linear_combination (1) * h96 + (-x^2 - 4*x + 1) * h97
  have h100 : (x^2 - 5)*u 4 0 + (-x^2 - 4*x + 1)*u 4 1 + (1 - x^2)*u 9 0 + (x^2 + 2*x + 1)*u 9 1 + (2*x + 2)*u 9 2 = 0 := by
    linear_combination (-x - 1) * h9 + (-2) * h57
  have h101 : (x + 1)*u 1 2 + (x - 1)*u 3 1 + (-4)*u 4 0 + (2 - 2*x)*u 4 1 = 0 := by
    linear_combination (-1) * h69 + (-1) * h57
  -- Subtracting earlier rows now expresses the second coordinate at joint four through two
  -- other components.
  have h102 : (1)*u 4 0 + (-1)*u 4 1 + (-1)*u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (x^2 + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-1) * h93 + (2) * h57
  have h103 : (4*x + 4)*u 4 0 + (x^2 - 1)*u 9 0 + (-x^2 - 2*x - 1)*u 9 1 + (-x^2 - 6*x - 1)*u 9 2 = 0 := by
    linear_combination (-1) * h100 + (x^2 + 4*x - 1) * h102
  have h104 : (-x - 1)*u 1 2 + (1 - x)*u 3 1 + (2*x + 2)*u 4 0 + (2 - 2*x)*u 9 2 = 0 := by
    linear_combination (-1) * h101 + (2*x - 2) * h102
  have h105 : (x^2 - 5)*u 4 0 + (x^2 + 4*x - 1)*u 6 1 + (-2*x - 2)*u 10 2 + (1 - x^2)*u 11 0 + (-x^2 - 2*x - 1)*u 11 1 = 0 := by
    linear_combination (x + 1) * h79 + (-2) * h78
  have h106 : (x + 1)*u 1 2 + (x - 1)*u 3 1 + (4)*u 4 0 + (2 - 2*x)*u 6 1 = 0 := by
    linear_combination (1) * h80 + (1) * h78
  have h107 : (1)*u 4 0 + (1)*u 6 1 + (1)*u 10 2 = 0 := by
    apply mul_left_cancel₀ (show (x^2 + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h89 + (2) * h78
  have h108 : (-4*x - 4)*u 4 0 + (-x^2 - 6*x - 1)*u 10 2 + (1 - x^2)*u 11 0 + (-x^2 - 2*x - 1)*u 11 1 = 0 := by
    linear_combination (1) * h105 + (-x^2 - 4*x + 1) * h107
  have h109 : (x + 1)*u 1 2 + (x - 1)*u 3 1 + (2*x + 2)*u 4 0 + (2*x - 2)*u 10 2 = 0 := by
    linear_combination (1) * h106 + (2*x - 2) * h107
  have h110 : (-2)*u 3 0 + (x - 1)*u 3 1 + (-x - 1)*u 3 2 + (2 - 2*x)*u 5 1 + (4)*u 7 0 = 0 := by
    linear_combination (1) * h81 + (-1) * h83
  have h111 : (-x^2 - 4*x + 1)*u 5 1 + (5 - x^2)*u 7 0 + (x^2 - 1)*u 9 0 + (x^2 + 2*x + 1)*u 9 1 + (-2*x - 2)*u 9 2 = 0 := by
    linear_combination (x + 1) * h82 + (-2) * h83
  have h112 : (-1)*u 5 1 + (-1)*u 7 0 + (1)*u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (x^2 + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h94 + (2) * h83
  have h113 : (2)*u 3 0 + (1 - x)*u 3 1 + (x + 1)*u 3 2 + (-2*x - 2)*u 7 0 + (2*x - 2)*u 9 2 = 0 := by
    linear_combination (-1) * h110 + (2*x - 2) * h112
  have h114 : (-4*x - 4)*u 7 0 + (1 - x^2)*u 9 0 + (-x^2 - 2*x - 1)*u 9 1 + (x^2 + 6*x + 1)*u 9 2 = 0 := by
    linear_combination (-1) * h111 + (x^2 + 4*x - 1) * h112
  have h115 : (x - 1)*u 1 2 + (x + 1)*u 3 0 + (x - 1)*u 3 2 + (-2*x - 2)*u 9 0 + (2 - 2*x)*u 9 2 = 0 := by
    linear_combination (-1) * h19 + (-1) * h71
  have h116 : (-x^3 - x^2 + x + 1)*u 1 2 + (2*x^2 + 4*x + 2)*u 3 1 + (-8*x - 8)*u 4 0 + (x^3 + x^2 + 3*x + 3)*u 9 0 + (x^3 + 3*x^2 + 11*x + 1)*u 9 2 = 0 := by
    linear_combination (-2) * h103 + (x^2 + 2*x + 1) * h71
  have h117 : (-x^3 - x^2 + x + 1)*u 1 2 + (2*x^2 + 4*x + 2)*u 3 1 + (8*x + 8)*u 7 0 + (x^3 + 5*x^2 + 3*x - 1)*u 9 0 + (x^3 - x^2 - 13*x - 3)*u 9 2 = 0 := by
    linear_combination (-2) * h114 + (x^2 + 2*x + 1) * h71
  have h118 : (x^3 + 3*x^2 - 5*x + 1)*u 1 2 + (-x^3 - x^2 - 3*x - 3)*u 3 0 + (-4*x^2 - 8*x - 4)*u 3 1 + (-x^3 + x^2 - 3*x + 3)*u 3 2 + (16*x + 16)*u 4 0 + (-8*x^2 - 16*x - 8)*u 9 2 = 0 := by
    linear_combination (-2) * h116 + (-x^2 - 3) * h115
  have h119 : (x^3 - x^2 + 3*x - 3)*u 1 2 + (-x^3 - 5*x^2 - 3*x + 1)*u 3 0 + (-4*x^2 - 8*x - 4)*u 3 1 + (-x^3 - 3*x^2 + 5*x - 1)*u 3 2 + (-16*x - 16)*u 7 0 + (8*x^2 + 16*x + 8)*u 9 2 = 0 := by
    linear_combination (-2) * h117 + (-x^2 - 4*x + 1) * h115
  have h120 : (2*x + 2)*u 1 2 + (2*x - 2)*u 3 1 + (4*x - 4)*u 9 2 + (x^2 + 6*x + 1)*u 10 2 + (x^2 - 1)*u 11 0 + (x^2 + 2*x + 1)*u 11 1 = 0 := by
    linear_combination (-2) * h104 + (-1) * h108
  have h121 : (-2*x - 2)*u 1 2 + (2 - 2*x)*u 3 1 + (x^2 + 2*x + 5)*u 10 2 + (x^2 - 1)*u 11 0 + (x^2 + 2*x + 1)*u 11 1 = 0 := by
    linear_combination (-2) * h109 + (-1) * h108
  have h122 : (-x^3 - 3*x^2 + 5*x - 1)*u 1 2 + (x^3 + x^2 + 3*x + 3)*u 3 0 + (4*x^2 + 8*x + 4)*u 3 1 + (x^3 - x^2 + 3*x - 3)*u 3 2 + (8*x^2 + 16*x + 8)*u 9 2 + (4*x^2 + 24*x + 4)*u 10 2 + (4*x^2 - 4)*u 11 0 + (4*x^2 + 8*x + 4)*u 11 1 = 0 := by
    linear_combination (-1) * h118 + (-4) * h108
  have h123 : (4)*u 3 0 + (2*x - 2)*u 3 1 + (-2*x - 2)*u 3 2 + (x^2 + 2*x + 5)*u 10 2 + (x^2 - 1)*u 11 0 + (-x^2 - 2*x - 1)*u 11 1 = 0 := by
    linear_combination (2) * h98 + (1) * h99
  have h124 : (4)*u 3 0 + (2 - 2*x)*u 3 1 + (2*x + 2)*u 3 2 + (4*x - 4)*u 9 2 + (x^2 + 6*x + 1)*u 10 2 + (x^2 - 1)*u 11 0 + (-x^2 - 2*x - 1)*u 11 1 = 0 := by
    linear_combination (2) * h113 + (1) * h99
  have h125 : (x^3 - x^2 + 3*x - 3)*u 1 2 + (-x^3 - 5*x^2 - 3*x + 1)*u 3 0 + (-4*x^2 - 8*x - 4)*u 3 1 + (-x^3 - 3*x^2 + 5*x - 1)*u 3 2 + (8*x^2 + 16*x + 8)*u 9 2 + (4*x^2 + 24*x + 4)*u 10 2 + (4*x^2 - 4)*u 11 0 + (-4*x^2 - 8*x - 4)*u 11 1 = 0 := by
    linear_combination (1) * h119 + (4) * h99
  have h126 : (2)*u 3 1 + (1 - x)*u 10 2 + (-x - 1)*u 11 0 + (-x - 1)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (x^2 + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-2*x - 2) * h72 + (1 - x) * h121
  have h127 : (2 - 2*x)*u 9 2 + (-x^2 - 4*x - 3)*u 10 2 + (1 - x^2)*u 11 0 + (-x^2 - 2*x - 1)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-1) * h120 + (-1) * h121
  -- Eliminate the last velocity at joint one to reduce the remaining system.
  have h128 : (-2*x^4 - 4*x^3 - 8*x^2 - 12*x - 6)*u 3 0 + (-2*x^4 - 12*x^3 - 8*x^2 - 36*x - 6)*u 3 1 + (-2*x^4 - 4*x^2 + 6)*u 3 2 + (-16*x^3 - 48*x^2 - 48*x - 16)*u 9 2 + (x^5 + 5*x^4 - 2*x^3 - 50*x^2 - 79*x - 3)*u 10 2 + (x^5 + 3*x^4 - 14*x^3 - 10*x^2 + 13*x + 7)*u 11 0 + (x^5 + 5*x^4 - 6*x^3 - 30*x^2 - 27*x - 7)*u 11 1 = 0 := by
    linear_combination (-2*x - 2) * h122 + (x^3 + 3*x^2 - 5*x + 1) * h121
  have h129 : (2*x^4 + 12*x^3 + 16*x^2 + 4*x - 2)*u 3 0 + (2*x^4 + 4*x^3 + 32*x^2 + 12*x + 14)*u 3 1 + (2*x^4 + 8*x^3 - 4*x^2 - 8*x + 2)*u 3 2 + (-16*x^3 - 48*x^2 - 48*x - 16)*u 9 2 + (-x^5 - x^4 - 14*x^3 - 54*x^2 - 65*x + 7)*u 10 2 + (-x^5 + x^4 - 10*x^3 - 6*x^2 + 11*x + 5)*u 11 0 + (-x^5 - x^4 + 6*x^3 + 22*x^2 + 27*x + 11)*u 11 1 = 0 := by
    linear_combination (-2*x - 2) * h125 + (-x^3 + x^2 - 3*x + 3) * h121
  have h130 : (-x - 1)*u 3 0 + (x - 1)*u 3 2 + (2*x + 2)*u 11 0 + (x - 1)*u 11 1 = 0 := by
    linear_combination (1) * h67 + (-1) * h126
  have h131 : (2)*u 3 0 + (-x - 1)*u 3 2 + (x^2 + 3)*u 10 2 + (x^2 - 1)*u 11 0 + (-x - 1)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h123 + (1 - x) * h126
  have h132 : (2)*u 3 0 + (x + 1)*u 3 2 + (2*x - 2)*u 9 2 + (4*x)*u 10 2 + (-x^2 - x)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h124 + (x - 1) * h126
  have h133 : (-x^3 - x^2 - 3*x - 3)*u 3 0 + (-x^3 + x^2 - 3*x + 3)*u 3 2 + (-8*x^2 - 16*x - 8)*u 9 2 + (-32*x)*u 10 2 + (-2*x^3 - 10*x^2 - 6*x + 2)*u 11 0 + (-x^3 - 7*x^2 - 19*x - 5)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (2*x + 2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h128 + (x^4 + 6*x^3 + 4*x^2 + 18*x + 3) * h126
  have h134 : (x^3 + 5*x^2 + 3*x - 1)*u 3 0 + (x^3 + 3*x^2 - 5*x + 1)*u 3 2 + (-8*x^2 - 16*x - 8)*u 9 2 + (-32*x)*u 10 2 + (2*x^3 + 2*x^2 + 6*x + 6)*u 11 0 + (x^3 + 11*x^2 + 11*x + 9)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (2*x + 2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h129 + (-x^4 - 2*x^3 - 16*x^2 - 6*x - 7) * h126
  have h135 : (-2*x^2 - 8*x - 6)*u 3 0 + (x^3 + 5*x^2 + 7*x + 3)*u 3 2 + (2*x^3 - 2*x^2 + 6*x - 6)*u 9 2 + (-4*x^3 + 4*x)*u 11 0 + (x^4 + 3*x^3 + 9*x^2 + 13*x + 6)*u 11 1 = 0 := by
    linear_combination (-x^2 - 4*x - 3) * h131 + (-x^2 - 3) * h127
  have h136 : (-2*x^2 - 8*x - 6)*u 3 0 + (-x^3 - 5*x^2 - 7*x - 3)*u 3 2 + (-2*x^3 + 2*x^2 - 6*x + 6)*u 9 2 + (4*x^3 - 4*x)*u 11 0 + (x^4 + 9*x^3 + 15*x^2 + 7*x)*u 11 1 = 0 := by
    linear_combination (-x^2 - 4*x - 3) * h132 + (-4*x) * h127
  have h137 : (x^3 + 5*x^2 + 7*x + 3)*u 3 0 + (x^3 + 3*x^2 - x - 3)*u 3 2 + (8*x^2 + 48*x + 8)*u 9 2 + (2*x^3 + 18*x^2 + 14*x - 2)*u 11 0 + (x^3 + 11*x^2 + 15*x + 5)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (x^2 + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-x^2 - 4*x - 3) * h133 + (32*x) * h127
  have h138 : (-x^5 - 9*x^4 - 26*x^3 - 26*x^2 - 5*x + 3)*u 3 0 + (-x^5 - 7*x^4 - 10*x^3 + 10*x^2 + 11*x - 3)*u 3 2 + (8*x^4 + 48*x^3 + 32*x^2 + 144*x + 24)*u 9 2 + (-2*x^5 - 10*x^4 - 52*x^3 - 36*x^2 - 10*x - 18)*u 11 0 + (-x^5 - 15*x^4 - 90*x^3 - 150*x^2 - 101*x - 27)*u 11 1 = 0 := by
    linear_combination (-x^2 - 4*x - 3) * h134 + (32*x) * h127
  have h139 : (-2*x - 2)*u 3 0 + (3*x + 1)*u 3 2 + (2*x - 2)*u 9 2 + (x^2 + 5*x + 2)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (x^2 + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h135 + (2*x^2 - 2*x) * h130
  have h140 : (2*x^3 - 2*x^2 - 10*x - 6)*u 3 0 + (-3*x^3 - x^2 - 9*x - 3)*u 3 2 + (-2*x^3 + 2*x^2 - 6*x + 6)*u 9 2 + (x^4 + 7*x^3 + 19*x^2 + 5*x)*u 11 1 = 0 := by
    linear_combination (1) * h136 + (-2*x^2 + 2*x) * h130
  have h141 : (x^3 + 7*x^2 + 7*x + 1)*u 3 0 + (-2*x^2 + 4*x - 2)*u 3 2 + (4*x^2 + 24*x + 4)*u 9 2 + (2*x^2 + 12*x + 2)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h137 + (-x^2 - 8*x + 1) * h130
  have h142 : (-x^5 - 7*x^4 - 26*x^3 - 22*x^2 - 5*x - 3)*u 3 0 + (-2*x^4 + 4*x^3 - 8*x^2 + 12*x - 6)*u 3 2 + (4*x^4 + 24*x^3 + 16*x^2 + 72*x + 12)*u 9 2 + (-6*x^4 - 36*x^3 - 88*x^2 - 44*x - 18)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (1) * h138 + (x^4 + 4*x^3 + 22*x^2 - 4*x + 9) * h130
  -- These rows involve just three components at joints three, nine and eleven.
  have h143 : (-3*x^4 - 14*x^3 - 16*x^2 + 6*x - 5)*u 3 2 + (-2*x^4 + 4*x^3 + 8*x^2 + 44*x + 10)*u 9 2 + (-x^5 - 8*x^4 - 40*x^3 - 66*x^2 - 31*x - 14)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (x + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-x^4 - 6*x^3 - 20*x^2 - 2*x - 3) * h139 + (2) * h142
  have h144 : (3*x^4 + 14*x^3 + 8*x^2 + 10*x - 3)*u 3 2 + (2*x^4 - 4*x^3 + 8*x^2 + 52*x + 6)*u 9 2 + (-x^5 - 10*x^4 - 36*x^3 - 66*x^2 - 35*x - 12)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (x^3 + 3*x^2 + 3*x + 9 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-x^4 - 6*x^3 - 20*x^2 - 2*x - 3) * h140 + (-2*x^2 + 4*x + 6) * h142
  have h145 : (x^2 - 2*x + 1)*u 3 2 + (-2*x^2 - 12*x - 2)*u 9 2 + (x^2 + 6*x + 1)*u 11 1 = 0 := by
    apply mul_left_cancel₀ (show (4*x^4 + 24*x^3 + 48*x^2 + 40*x + 12 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-x^4 - 6*x^3 - 20*x^2 - 2*x - 3) * h141 + (-x^2 - 6*x - 1) * h142
  -- Eliminate the second component at joint eleven to obtain two equations in two unknowns.
  have h146 : (-3*x^4 - 20*x^3 - 34*x^2 - 20*x - 3)*u 3 2 + (-2*x^4 + 12*x^2 - 16*x + 6)*u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (2*x^5 + 14*x^4 + 52*x^3 + 44*x^2 + 10*x + 6 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-x^5 - 8*x^4 - 40*x^3 - 66*x^2 - 31*x - 14) * h144 + (x^5 + 10*x^4 + 36*x^3 + 66*x^2 + 35*x + 12) * h143
  have h147 : (-x^3 + 3*x^2 + 9*x - 3)*u 3 2 + (2*x^3 + 18*x^2 + 38*x + 6)*u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (x^4 + 6*x^3 + 20*x^2 + 2*x + 3 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (-x^5 - 8*x^4 - 40*x^3 - 66*x^2 - 31*x - 14) * h145 + (-x^2 - 6*x - 1) * h143
  -- The final cancellation uses a polynomial with positive coefficients and no constant term.
  -- Strict positivity of x matters here.
  have h148 : (-1)*u 3 2 = 0 := by
    apply mul_left_cancel₀ (show (4*x^6 + 32*x^5 + 160*x^4 + 264*x^3 + 124*x^2 + 56*x : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    linear_combination (x^2 + 6*x + 1) * h146 + (x^3 - 3*x^2 + 3*x - 1) * h147

  -- Back substitution.
  have z11 : u 3 2 = 0 := by
    have ne : (-1 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 1 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    exact h148
  -- The preceding two-variable relation now determines the third coordinate at joint nine.
  have z29 : u 9 2 = 0 := by
    apply mul_left_cancel₀ (show (2*x^3 + 18*x^2 + 38*x + 6 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z11, mul_zero, add_zero, zero_add] using h147
  have z34 : u 11 1 = 0 := by
    have ne : (-x^5 - 8*x^4 - 40*x^3 - 66*x^2 - 31*x - 14 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < x^5 + 8*x^4 + 40*x^3 + 66*x^2 + 31*x + 14 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z11, z29, mul_zero, add_zero, zero_add] using h143
  -- With those components fixed, each earlier pivot determines another coordinate.
  have z9 : u 3 0 = 0 := by
    have ne : (-x^5 - 7*x^4 - 26*x^3 - 22*x^2 - 5*x - 3 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < x^5 + 7*x^4 + 26*x^3 + 22*x^2 + 5*x + 3 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z11, z29, z34, mul_zero, add_zero, zero_add] using h142
  have z33 : u 11 0 = 0 := by
    apply mul_left_cancel₀ (show (2*x + 2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z9, z11, z34, mul_zero, add_zero, zero_add] using h130
  have z32 : u 10 2 = 0 := by
    have ne : (-x^2 - 4*x - 3 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < x^2 + 4*x + 3 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z29, z33, z34, mul_zero, add_zero, zero_add] using h127
  have z10 : u 3 1 = 0 := by
    apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z32, z33, z34, mul_zero, add_zero, zero_add] using h126
  have z5 : u 1 2 = 0 := by
    have ne : (-2*x - 2 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 2*x + 2 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z10, z32, z33, z34, mul_zero, add_zero, zero_add] using h121
  have z21 : u 7 0 = 0 := by
    apply mul_left_cancel₀ (show (4*x + 4 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z32, z33, z34, mul_zero, add_zero, zero_add] using h99
  have z12 : u 4 0 = 0 := by
    have ne : (-4*x - 4 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 4*x + 4 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z32, z33, z34, mul_zero, add_zero, zero_add] using h108
  have z27 : u 9 0 = 0 := by
    have ne : (-2*x - 2 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 2*x + 2 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z5, z9, z11, z29, mul_zero, add_zero, zero_add] using h115
  have z28 : u 9 1 = 0 := by
    have ne : (-2 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 2 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z5, z10, z27, z29, mul_zero, add_zero, zero_add] using h71
  have z16 : u 5 1 = 0 := by
    have ne : (-1 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 1 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z21, z29, mul_zero, add_zero, zero_add] using h112
  have z17 : u 5 2 = 0 := by
    apply mul_left_cancel₀ (show (x + 1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z16, z21, mul_zero, add_zero, zero_add] using h83
  have z19 : u 6 1 = 0 := by
    apply mul_left_cancel₀ (show (1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z12, z32, mul_zero, add_zero, zero_add] using h107
  have z20 : u 6 2 = 0 := by
    apply mul_left_cancel₀ (show (x + 1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z12, z19, mul_zero, add_zero, zero_add] using h78
  have z13 : u 4 1 = 0 := by
    have ne : (-1 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 1 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z12, z29, mul_zero, add_zero, zero_add] using h102
  have z14 : u 4 2 = 0 := by
    have ne : (-x - 1 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < x + 1 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z12, z13, mul_zero, add_zero, zero_add] using h57
  have z22 : u 7 1 = 0 := by
    apply mul_left_cancel₀ (show (1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z21, z32, mul_zero, add_zero, zero_add] using h97
  have z23 : u 7 2 = 0 := by
    apply mul_left_cancel₀ (show (x + 1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z21, z22, mul_zero, add_zero, zero_add] using h62
  have z24 : u 8 0 = 0 := by
    have ne : (-x - 1 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < x + 1 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z29, mul_zero, add_zero, zero_add] using h91
  have z25 : u 8 1 = 0 := by
    have ne : (-2 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 2 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z24, z29, mul_zero, add_zero, zero_add] using h76
  have z30 : u 10 0 = 0 := by
    apply mul_left_cancel₀ (show (x + 1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z32, mul_zero, add_zero, zero_add] using h86
  have z31 : u 10 1 = 0 := by
    have ne : (-2 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 2 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z30, z32, mul_zero, add_zero, zero_add] using h64
  have z15 : u 5 0 = 0 := by
    apply mul_left_cancel₀ (show (1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z21, mul_zero, add_zero, zero_add] using h27
  have z18 : u 6 0 = 0 := by
    have ne : (-1 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 1 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z12, mul_zero, add_zero, zero_add] using h26
  have z26 : u 8 2 = 0 := by
    apply mul_left_cancel₀ (show (1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z29, mul_zero, add_zero, zero_add] using h28
  have z4 : u 1 1 = 0 := by
    apply mul_left_cancel₀ (show (1 : ℝ) ≠ 0 by positivity)
    rw [mul_zero]
    simpa only [z10, mul_zero, add_zero, zero_add] using h25
  have z35 : u 11 2 = 0 := by
    have ne : (-1 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 1 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    simpa only [z32, mul_zero, add_zero, zero_add] using h29
  have z7 : u 2 1 = 0 := by
    have ne : (-1 : ℝ) ≠ 0 := by
      have hh : (0:ℝ) < 1 := by positivity
      intro he; linarith only [he, hh]
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    exact h56
  -- Use the original hypotheses for the remaining pinned components.
  have z1 := h31
  have z0 := h30
  have z2 := h32
  have z3 := h35
  have z6 := h33
  have z8 := h34
  -- Check all thirty-six coordinates using the solved scalar equations.
  funext i j
  fin_cases i <;> fin_cases j
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · exact z6
  · exact z7
  · exact z8
  · exact z9
  · exact z10
  · exact z11
  · exact z12
  · exact z13
  · exact z14
  · exact z15
  · exact z16
  · exact z17
  · exact z18
  · exact z19
  · exact z20
  · exact z21
  · exact z22
  · exact z23
  · exact z24
  · exact z25
  · exact z26
  · exact z27
  · exact z28
  · exact z29
  · exact z30
  · exact z31
  · exact z32
  · exact z33
  · exact z34
  · exact z35

end CrossMath.Struts
