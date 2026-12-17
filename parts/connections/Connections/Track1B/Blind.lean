import Synergetics.PackingE8

/-!
# Track 1B, item 1.5: the blind quartic vanishes on all 240 E8 roots

Source: the project's private notes on a blind quartic (not published). They give
F(x) = 9 x1 x2 (x3^2 - x4^2) and argue that it vanishes on all 240 E8 root directions. The
normalized directions have either two nonzero coordinates, where x1 x2 nonzero forces the
other coordinates to vanish, or eight coordinates of equal magnitude, where x3^2 = x4^2.
Homogeneity carries the zero along the entire ray. The notes also list the direction
(1,1,1,0,0,0,0,0) / sqrt 3; the normalizer is sqrt 3, which gives quartic value exactly 1.

The root set is the repo's own `Synergetics.Packing.E8.roots`, in doubled
integer coordinates (all coordinates of one parity, sum divisible by four,
squared length 8), with `roots_count : roots.card = 240`,
`minimal_count` and `root_iff`. Coordinates x1..x4 of the source are
indices 0..3 here. The claim is correct as stated.

Idea of the argument. In doubled coordinates a root `p` is of one of two kinds. Either `p` is
twice an integer vector `x` with squared length 2, so two entries of `x` are `+-1` and the rest
are `0`; or all eight entries of `p` are odd with squares summing to 8, so every entry is `+-1`.
In the first kind, if `x0` and `x1` are both nonzero they already use up the whole squared
length, so `x2 = x3 = 0` and the factor `x2^2 - x3^2` is zero; if `x0` or `x1` is zero the
product `x0 x1` is zero. In the second kind `p2^2 = p3^2 = 1`, so the factor `p2^2 - p3^2` is
zero. Scaling by a real `r` multiplies the quartic by `r^4`, so it vanishes along the whole ray.
The witness theorem shows the quartic is not identically zero.

Comparison with published work. Statement: our own hand computation (not formalized here)
shows the two nonzero pure second derivatives of the quartic, `18 x0 x1` and `-18 x0 x1`,
cancel, so the quartic is harmonic. [CK2007] (abstract only) names the minimal vectors of E8 as
a sharp configuration, that is, one with `m` distinct distances that is a spherical
`(2m-1)`-design; the abstract does not give the strength for E8. Our own derivation (not read in
a source): in undoubled coordinates the root dot products are integers. For distinct,
non-antipodal roots the sum and the difference are nonzero lattice vectors of squared length at
least 2, so the dot product lies between `-1` and `1`; antipodes give `-2`. With `e_i` the
coordinate unit vectors, pairing `e0+e1` with `-e0-e1`, `-e0+e2`, `e2+e3` and `e0+e2` realizes
`-2`, `-1`, `0` and `1`. The squared distance is `4` minus twice the dot product, so `m = 4` and
sharpness makes the normalized roots a spherical 7-design. A design of strength at least 4
reproduces the sphere average of this quartic, which is zero because swapping coordinates 2 and 3
preserves the sphere measure and negates the quartic; so the average over the roots is zero.
That is weaker than the pointwise vanishing proved here. The proof treats an arbitrary root by
splitting on its two
parity families; `roots_count` supplies the number 240. The recorded searches covered E8,
harmonic quartics and spherical designs; we did not search for the displayed polynomial by its
formula, and the sources consulted did not identify it. Route: direct case split on the two
coordinate families; we read no published proof of this statement and make no route comparison.

References and reading scope of each source.

* [Hum1990] J. E. Humphreys, "Reflection Groups and Coxeter Groups", Cambridge University
  Press, 1990, doi:10.1017/CBO9780511623646 (catalogue entry only; Chapter 2 is titled
  "Classification of finite reflection groups"). Background: the Weyl group of the E8 root
  system is a finite reflection group; the text was not read and no theorem is claimed.
* [CK2007] H. Cohn and A. Kumar, "Universally optimal distribution of points on spheres",
  J. Amer. Math. Soc. 20 (2007) 99-148, doi:10.1090/S0894-0347-06-00546-7,
  arXiv:math/0607446 (abstract only). A configuration with `m` distinct inter-point distances
  that is a spherical `(2m-1)`-design is called sharp; the abstract names the minimal vectors
  of E8 as an example.
* [WikiELattice2026] Wikipedia contributors, "E8 lattice", Wikipedia, 2026,
  en.wikipedia.org/wiki/E8_lattice (section Properties: 112 shortest vectors have two nonzero
  integer entries `+-1`, and 128 have eight entries `+-1/2`). In the project's doubled
  coordinates, `k` minus signs in the odd family give coordinate sum `8 - 2k`; the lattice
  requires it to be divisible by four, so `k` is even. The two counts agree with `even_count`
  and `odd_count` in the root file.
-/

namespace Connections.Track1B.Blind

open Synergetics.Packing Synergetics.Packing.E8

/-- The blind quartic of the source, over any commutative ring. -/
def quartic {R : Type*} [CommRing R] (x : Fin 8 -> R) : R :=
  9 * x 0 * x 1 * (x 2 ^ 2 - x 3 ^ 2)

/-- Homogeneity of degree four: scaling every coordinate by `r` scales the quartic by `r^4`,
because each of the four coordinate factors in every term picks up one `r`. -/
theorem quartic_smul {R : Type*} [CommRing R] (r : R) (x : Fin 8 -> R) :
    quartic (fun i => r * x i) = r ^ 4 * quartic x := by
  unfold quartic
  ring

/-- A nonzero integer has square at least 1: its square is positive, and positive integers are
at least 1. Helper for the counting arguments below. -/
private theorem one_le_sq {a : Int} (h : Not (a = 0)) : 1 <= a ^ 2 := by
  have := sq_pos_of_ne_zero h
  omega

/-- The quartic vanishes at every minimal vector of E8 in doubled
coordinates (the 240 roots, see `minimal_count` and `root_iff`). Proof: a lattice point is
either twice an integer vector or has all entries odd (`member_cases`), and each kind is
handled by squared-length counting, as described in the header. -/
theorem quartic_minimal (p : V) (hm : member p) (hn : sqNorm p = 8) :
    quartic p = 0 := by
  -- Write the squared length as an explicit sum of eight squares.
  unfold sqNorm at hn
  simp only [Fin.sum_univ_eight] at hn
  unfold quartic
  rcases member_cases hm with h | ho
  -- Kind 1: `p = 2x` for an integer vector `x`; then `4 * (sum of squares of x) = 8`.
  . cases h with
    | intro x hx =>
      rw [hx.1] at hn
      rw [hx.1]
      simp only [twice] at hn
      simp only [twice]
      -- If `x0 = 0` or `x1 = 0` the factor `x0 x1` kills the quartic.
      by_cases a : x 0 = 0
      . simp [a]
      by_cases b : x 1 = 0
      . simp [b]
      -- Otherwise `x0^2 >= 1` and `x1^2 >= 1` (nonzero integers), which already use up the
      -- budget `x0^2 + ... + x7^2 = 2`; so the remaining squares, all `>= 0`, must be zero.
      have ha := one_le_sq a
      have hb := one_le_sq b
      have h2 : x 2 ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5),
          sq_nonneg (x 6), sq_nonneg (x 7)]
      have h3 : x 3 ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5),
          sq_nonneg (x 6), sq_nonneg (x 7)]
      -- The quartic in these coordinates is `144 x0 x1 (x2^2 - x3^2)`, since `p = 2x` and
      -- `2^4 * 9 = 144`; it is zero because `x2^2 = 0 = x3^2`.
      linear_combination 144 * x 0 * x 1 * h2 - 144 * x 0 * x 1 * h3
  -- Kind 2: every entry of `p` is odd, hence nonzero.
  . have odd (i : Fin 8) : 1 <= p i ^ 2 := one_le_sq (by have := ho i; omega)
    -- Each of the eight squares is `>= 1` and their sum is 8, so `p2^2` and `p3^2` can be at
    -- most 1 (the other seven already contribute at least 7); `linarith` adds these up.
    have h2 : p 2 ^ 2 = 1 := by
      linarith [odd 0, odd 1, odd 2, odd 3, odd 4, odd 5, odd 6, odd 7]
    have h3 : p 3 ^ 2 = 1 := by
      linarith [odd 0, odd 1, odd 2, odd 3, odd 4, odd 5, odd 6, odd 7]
    -- Here `p2^2 - p3^2 = 1 - 1 = 0`, so the quartic `9 p0 p1 (p2^2 - p3^2)` is zero.
    linear_combination 9 * p 0 * p 1 * h2 - 9 * p 0 * p 1 * h3

/-- Every element of the 240-element root set has quartic value zero. By `root_iff`, membership
supplies both hypotheses of `quartic_minimal`: lattice membership and squared length 8. -/
theorem quartic_root (p : V) (hp : Membership.mem roots p) : quartic p = 0 :=
  quartic_minimal p ((root_iff p).mp hp).1 ((root_iff p).mp hp).2

/-- Zero along every real multiple of a root. A doubled root has length `sqrt 8`, so the
scalars `1/(2 sqrt 2)` and `-1/(2 sqrt 2)` give the two unit vectors on its line (the
normalized root and its antipode). The integer quartic of the root is zero; after casting to the
reals, homogeneity gives `r^4 * 0 = 0` at every real multiple of the root. -/
theorem quartic_ray (p : V) (hp : Membership.mem roots p) (r : Real) :
    quartic (fun i => r * (p i : Real)) = 0 := by
  -- The quartic of the integer vector, computed over the reals, is the integer quartic cast to
  -- the reals (the quartic is a polynomial with integer coefficients).
  have cast : quartic (fun i => (p i : Real)) = ((quartic p : Int) : Real) := by
    unfold quartic
    push_cast
    ring
  -- Pull out `r^4`, replace the real quartic by the cast integer one, which is zero.
  rw [quartic_smul, cast, quartic_root p hp]
  simp

/-- The full claim: the root set has exactly 240 elements and the quartic is zero on
every real multiple of each of them. The count is `roots_count`; the vanishing is `quartic_ray`. -/
theorem quartic_all_240 :
    roots.card = 240 /\
      forall p : V, Membership.mem roots p ->
        forall r : Real, quartic (fun i => r * (p i : Real)) = 0 :=
  And.intro roots_count (fun p hp r => quartic_ray p hp r)

/-- The unit witness (1,1,1,0,0,0,0,0)/sqrt 3 gives quartic value 1, so the
quartic is not the zero function. By hand: with `s = sqrt 3`, `x0 = x1 = x2 = 1/s` and
`x3 = 0`, the value is `9 * (1/s)^2 * (1/s)^2 = 9 / 9 = 1`. -/
theorem quartic_witness :
    quartic (fun i : Fin 8 => if (i : Nat) < 3 then 1 / Real.sqrt 3 else 0) = 1 := by
  -- Facts about `sqrt 3`: its square is 3, and it is nonzero (needed to clear denominators).
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : Not (Real.sqrt 3 = 0) := (Real.sqrt_pos.mpr (by norm_num)).ne'
  -- Evaluate the quartic at the witness, clear denominators, and finish with `(sqrt 3)^2 = 3`.
  simp only [quartic]
  norm_num
  field_simp
  nlinarith [h]

end Connections.Track1B.Blind
