import Synergetics.PackingE8

/-!
# Track 1B, item 1.5: the blind quartic vanishes on all 240 E8 roots

Source: C:\Users\17175\Downloads\math\Geiger.pdf, page 1 (text layer; the
PDF's subscripts and superscripts are written here in ASCII):

  "F(x) = 9 x1 x2 (x3^2 - x4^2)"
  "The normalized E8 directions have either two nonzero coordinates or eight
   coordinates of equal magnitude. In the first case x1x2 forces the other
   coordinates to vanish whenever it is nonzero. In the second, x3^2 = x4^2.
   Homogeneity preserves the zero along the entire ray."
  "(1,1,1,0,0,0,0,0) / sqrt3   50%   73.106%"

The square-root denominator is read from the PDF text layer: pdftotext
-layout renders it "/ 3" with a dropped glyph; pypdf extraction gives the
square-root character (U+221A) before the 3. Read literally, "/ 3" would give
quartic value 1/9; "/ sqrt 3" gives exactly 1, which agrees with 73.106%.

The root set is the repo's own `Synergetics.Packing.E8.roots`, in doubled
integer coordinates (all coordinates of one parity, sum divisible by four,
squared length 8), with `roots_count : roots.card = 240`,
`minimal_count` and `root_iff`. Coordinates x1..x4 of the source are
indices 0..3 here. The claim is correct as stated.

References (checked 2026-12-16 at the pages named).

* E8 is one of the finite reflection groups in the classification; see
  J. E. Humphreys, "Reflection Groups and Coxeter Groups", Cambridge
  University Press, 1990, doi:10.1017/CBO9780511623646, Chapter 2,
  "Classification of finite reflection groups" (chapter title checked on the
  publisher page; text not read).
* The 240 roots are the minimal vectors of the E8 lattice, listed as an
  example of a sharp configuration in H. Cohn and A. Kumar, "Universally
  optimal distribution of points on spheres", J. Amer. Math. Soc. 20 (2007)
  99-148, doi:10.1090/S0894-0347-06-00546-7, arXiv:math/0607446 (abstract
  page).
* Vanishing of this quartic on the 240 roots is a finite check; we did not
  search the literature for this particular polynomial.
-/

namespace Connections.Track1B.Blind

open Synergetics.Packing Synergetics.Packing.E8

/-- The blind quartic of the source, over any commutative ring. -/
def quartic {R : Type*} [CommRing R] (x : Fin 8 -> R) : R :=
  9 * x 0 * x 1 * (x 2 ^ 2 - x 3 ^ 2)

/-- Homogeneity of degree four. -/
theorem quartic_smul {R : Type*} [CommRing R] (r : R) (x : Fin 8 -> R) :
    quartic (fun i => r * x i) = r ^ 4 * quartic x := by
  unfold quartic
  ring

private theorem one_le_sq {a : Int} (h : Not (a = 0)) : 1 <= a ^ 2 := by
  have := sq_pos_of_ne_zero h
  omega

/-- The quartic vanishes at every minimal vector of E8 in doubled
coordinates (the 240 roots, see `minimal_count` and `root_iff`). -/
theorem quartic_minimal (p : V) (hm : member p) (hn : sqNorm p = 8) :
    quartic p = 0 := by
  unfold sqNorm at hn
  simp only [Fin.sum_univ_eight] at hn
  unfold quartic
  rcases member_cases hm with h | ho
  . cases h with
    | intro x hx =>
      rw [hx.1] at hn
      rw [hx.1]
      simp only [twice] at hn
      simp only [twice]
      by_cases a : x 0 = 0
      . simp [a]
      by_cases b : x 1 = 0
      . simp [b]
      have ha := one_le_sq a
      have hb := one_le_sq b
      have h2 : x 2 ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5),
          sq_nonneg (x 6), sq_nonneg (x 7)]
      have h3 : x 3 ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5),
          sq_nonneg (x 6), sq_nonneg (x 7)]
      linear_combination 144 * x 0 * x 1 * h2 - 144 * x 0 * x 1 * h3
  . have odd (i : Fin 8) : 1 <= p i ^ 2 := one_le_sq (by have := ho i; omega)
    have h2 : p 2 ^ 2 = 1 := by
      linarith [odd 0, odd 1, odd 2, odd 3, odd 4, odd 5, odd 6, odd 7]
    have h3 : p 3 ^ 2 = 1 := by
      linarith [odd 0, odd 1, odd 2, odd 3, odd 4, odd 5, odd 6, odd 7]
    linear_combination 9 * p 0 * p 1 * h2 - 9 * p 0 * p 1 * h3

/-- The same statement for the explicit 240-element root list. -/
theorem quartic_root (p : V) (hp : Membership.mem roots p) : quartic p = 0 :=
  quartic_minimal p ((root_iff p).mp hp).1 ((root_iff p).mp hp).2

/-- Zero along every real ray through a root, at every radius (including the
unit-normalized roots, radius 1/(2 sqrt 2) in doubled coordinates, and the
antipodes, negative radius). -/
theorem quartic_ray (p : V) (hp : Membership.mem roots p) (r : Real) :
    quartic (fun i => r * (p i : Real)) = 0 := by
  have cast : quartic (fun i => (p i : Real)) = ((quartic p : Int) : Real) := by
    unfold quartic
    push_cast
    ring
  rw [quartic_smul, cast, quartic_root p hp]
  simp

/-- The full claim: the list has exactly 240 roots and the quartic is zero on
every ray through each of them. -/
theorem quartic_all_240 :
    roots.card = 240 /\
      forall p : V, Membership.mem roots p ->
        forall r : Real, quartic (fun i => r * (p i : Real)) = 0 :=
  And.intro roots_count (fun p hp r => quartic_ray p hp r)

/-- The unit witness (1,1,1,0,0,0,0,0)/sqrt 3 gives quartic value 1, so the
quartic is not the zero function. Under the source's binary softmax, this
gives approximately 73.106%. -/
theorem quartic_witness :
    quartic (fun i : Fin 8 => if (i : Nat) < 3 then 1 / Real.sqrt 3 else 0) = 1 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Not (Real.sqrt 3 = 0) := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [quartic]
  norm_num
  field_simp
  nlinarith [h]

end Connections.Track1B.Blind
