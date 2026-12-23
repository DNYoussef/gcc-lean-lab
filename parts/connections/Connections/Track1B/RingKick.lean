import Discovery.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Track 1B, item 1.4: the ring-of-four kick experiment (I50)

Source: the project's private notes on ring experiments (item I50; not published). They
compare three phase configurations on a ring of four oscillators: A, quarter turns
(0, 90, 180, 270 degrees); B, alternating opposites (0, 180, 0, 180); C, adjacent pairs
(0, 0, 180, 180). The protocol advances the first oscillator by exactly 60 degrees and
releases it. At 60 degrees the notes give R_A = R_B = R_C = 1/4 and rates K/8, 3K/4, 3K/8.
With s = sin(delta/2) they give r_A = s^3, r_B = 2 s (1 - s^2), r_C = s (1 - s^2). For
kicks from 0 to 90 degrees, the normalized minimum gap is g(s) = s - 2 s^3. It is
maximized at s = 1/sqrt 6, which is a kick of about 48.19 degrees. The notes say the
scheme assumes a known coupling strength and the three specified candidate configurations.

Model: `Discovery.Ring` (dtheta_i/dt = K times the sum of sin(theta_j -
theta_i) over the two ring neighbours). The coherence R is the length of the average of
the four unit vectors pointing at the oscillator phases; `Q` is R^2 and `slope` is dQ/dt
at any instant when the equations of motion hold (`slope_eq`). Here R = sqrt Q. The claims
are correct as stated: R = sin(delta/2)/2 after the kick (for 0 <= delta <= 2 pi),
dR/dt = K r with the three r above (for 0 < delta < 2 pi), and on 0 <= delta <= pi/2 the normalized gap is
s - 2 s^3, maximized exactly at delta = arccos(2/3) = 2 arcsin(1/sqrt 6)
(about 48.19 degrees); evaluating the gap there gives 2/(3 sqrt 6) (about
0.2722). For `0 < d <= pi/2` the smallest separation
of the three derivatives is `|K|` times the normalized gap. At `K = 0`
all three derivatives vanish. The following rule uses known, nonzero K.
For a fixed kick with distinct predictions, it chooses the nearest prediction.
On paper, this recovers the
configuration when the absolute error in the measured dR/dt is strictly less than half the
smallest separation between predictions (at exactly half, the midpoint of a closest pair
is a tie). At 30 degrees and at the optimum the normalized half-gaps are about 0.112071934
and 0.136082763. The source's cutoffs 0.1121 and 0.1361 round these upward. For a
guaranteed bound on the absolute error in dR/dt, use the exact normalized half-gap times
|K| and require the error to be strictly below it.
`Discovery.Ring` supplies `one_B`, `one_C` and `slope_eq`, and separately
verifies a two-site pulse readout; this file adds the source's one-site kick
slope protocol.

What is proved, in plain words. Start from the kicked state (oscillator 1 advanced
by an angle d, the other three at their configuration A, B or C phases). Then:
(1) the squared coherence Q is sin(d/2)^2 / 4 in all three configurations, so R alone
cannot tell them apart (`kick_Q_A`, `kick_Q_B`, `kick_Q_C`, `kick_R`); (2) the instantaneous
derivative dQ/dt is K s^4, 2 K s^2 (1 - s^2), K s^2 (1 - s^2) for A, B, C, with
s = sin(d/2) (`kick_slope_A/B/C`); (3) for any flow that satisfies the equations of
motion at one instant, dR/dt = dQ/dt / (2 R) = K r (`rate_of`, `rate_A/B/C`; the
hypothesis 0 < d < 2 pi gives sin(d/2) > 0, so R > 0 and the quotient is defined);
(4) at d = 60 degrees the numbers are the ones quoted from
the notes (`sixty`); (5) on kicks 0 <= d <= pi/2 the smallest pairwise separation of the
three normalized rates is the A-C separation s - 2 s^3, and a one-line factorisation
(a - 2 a^3) - (s - 2 s^3) = 2 (s - a)^2 (s + 2 a), valid when a^2 = 1/6 and a > 0, shows
it is strictly largest at s = a = 1/sqrt 6 (`gap_eq`, `cubic_max`, `opt_angle`,
`optimal_kick`). The proof uses trigonometric identities (half-angle formulas, the
Pythagorean identity) for the slopes and the chain rule for sqrt to turn them into
dR/dt. The factored difference is nonnegative and vanishes only at s = a, so the cubic has a
unique maximum without any differentiation; arccos undoes cos on [0, pi], which recovers
the unique angle.
The optimality theorem compares kicks from 0 to 90 degrees using the smallest gap among
all three pairs. The Q and slope identities hold for all real angles; the dR/dt formulas
are stated for 0 < d < 2 pi. Not covered: optimizing for one pair only, measurement
noise, unknown or sign-changing K, and any claim that the experiment has been run.

How the route compares. The rate calculation is the
chain rule for the square root. For each kick angle the three predicted derivatives
are computed and the smallest pairwise separation taken; the angle calculation maximizes
that separation over the allowed kicks. The abstract of [DetteTitoff2009] concerns T-optimal designs
for discriminating between regression models, a different setting. We did not find this
kick protocol, its three rates, or the angle arccos(2/3) in the sources consulted, so no
published proof was compared; the abstracts checked did not mention them and no full text was read.
The abstract of [RodriguesPeronJiKurths2016] describes a
review of Kuramoto synchronization on complex networks; the equations and the definition of
squared coherence used here are in `Discovery.Ring`. The abstract of [DenesSandorNeda2019]
studies stationary patterns in a ring of identical, locally coupled Kuramoto oscillators and
reports unstable saddle states that limit prediction of which stationary state a run reaches.

References. The comparisons here use the abstracts in the versions linked below.

* [RodriguesPeronJiKurths2016] F. A. Rodrigues, T. K. D. M. Peron, P. Ji, J. Kurths,
  "The Kuramoto model in complex networks", Physics Reports 610 (2016) 1-98,
  doi:10.1016/j.physrep.2015.10.008. See arXiv:1511.07139v1, p. 1.
  https://arxiv.org/pdf/1511.07139v1
* [DenesSandorNeda2019] K. Denes, B. Sandor, Z. Neda, "Pattern selection in a ring of
  Kuramoto oscillators", Communications in Nonlinear Science and Numerical Simulation
  78 (2019) 104868. See arXiv:1801.03028v2, p. 1.
  https://arxiv.org/pdf/1801.03028v2
* [DetteTitoff2009] H. Dette, S. Titoff, "Optimal discrimination designs", Annals of
  Statistics 37 (2009) 2056-2082. See arXiv:0908.1912v1, first page.
  https://arxiv.org/pdf/0908.1912v1
-/

noncomputable section

namespace Connections.Track1B.RingKick

open Real Discovery.Ring

/-- Half-angle identity cos d = 1 - 2 sin(d/2)^2. It rewrites 1 - cos d in terms of sin(d/2),
the common variable of the coherence and gap formulas. -/
private theorem cos_half (d : Real) : cos d = 1 - 2 * sin (d / 2) ^ 2 := by
  -- write d as 2 (d/2) on the left only, then use cos 2x = 2 cos^2 x - 1
  conv_lhs => rw [show d = 2 * (d / 2) by ring]
  rw [cos_two_mul]
  -- replace cos^2 by 1 - sin^2 (Pythagorean identity at d/2); what remains is linear
  linarith [sin_sq_add_cos_sq (d / 2)]

/-- For s = sin(d/2), the double-angle identity and cos^2 x = 1 - sin^2 x give
(sin d)^2 = 4 s^2 (1 - s^2). -/
private theorem sin_sq_half (d : Real) :
    sin d ^ 2 = 4 * sin (d / 2) ^ 2 * (1 - sin (d / 2) ^ 2) := by
  -- with x = d/2, squaring sin 2x = 2 sin x cos x gives (sin d)^2 = 4 (sin x)^2 (cos x)^2
  conv_lhs => rw [show d = 2 * (d / 2) by ring]
  rw [sin_two_mul]
  -- the difference from the target is 4 s^2 times (cos^2 x - (1 - sin^2 x)), which is 0
  linear_combination 4 * sin (d / 2) ^ 2 * cos_sq' (d / 2)

/-! ## Coherence immediately after the kick (first site advanced by d) -/

/-- Configuration A (0, 90, 180, 270 degrees) with site 1 advanced by d: Q = sin(d/2)^2 / 4.
Here Q = (X^2 + Y^2)/16 with X, Y the sums of cosines and sines; X = cos d - 1, Y = sin d. -/
theorem kick_Q_A (d : Real) : Q d (Real.pi / 2) Real.pi (Real.pi + Real.pi / 2) = sin (d / 2) ^ 2 / 4 := by
  -- expand (1 - cos d)^2 + (sin d)^2 and use (sin d)^2 + (cos d)^2 = 1 to get 2 (1 - cos d);
  -- the half-angle identity makes that 4 sin(d/2)^2, and dividing by 16 gives Q
  simp only [Q, X, Y, sin_add, cos_add, sin_pi, cos_pi, sin_pi_div_two, cos_pi_div_two]
  linear_combination (1 / 16) * sin_sq_add_cos_sq d - (1 / 8) * cos_half d

/-- Configuration B (0, 180, 0, 180) with site 1 advanced by d: again Q = sin(d/2)^2 / 4
(X = cos d - 1, Y = sin d, as in A). -/
theorem kick_Q_B (d : Real) : Q d Real.pi 0 Real.pi = sin (d / 2) ^ 2 / 4 := by
  simp only [Q, X, Y, sin_pi, cos_pi, sin_zero, cos_zero]
  linear_combination (1 / 16) * sin_sq_add_cos_sq d - (1 / 8) * cos_half d

/-- Configuration C (0, 0, 180, 180) with site 1 advanced by d: again Q = sin(d/2)^2 / 4.
So A, B, C have the same R right after the kick and R cannot separate them. -/
theorem kick_Q_C (d : Real) : Q d 0 Real.pi Real.pi = sin (d / 2) ^ 2 / 4 := by
  simp only [Q, X, Y, sin_pi, cos_pi, sin_zero, cos_zero]
  linear_combination (1 / 16) * sin_sq_add_cos_sq d - (1 / 8) * cos_half d

/-- R = sqrt Q = sin(d/2)/2 for a kick angle d in [0, 2 pi]: sin(d/2) >= 0 there, so the
square root of the square is the number itself. -/
theorem kick_R {d : Real} (h0 : 0 <= d) (h1 : d <= 2 * Real.pi) :
    Real.sqrt (sin (d / 2) ^ 2 / 4) = sin (d / 2) / 2 := by
  -- d/2 lies in [0, pi], where sine is nonnegative
  have hs : 0 <= sin (d / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [show sin (d / 2) ^ 2 / 4 = (sin (d / 2) / 2) ^ 2 by ring]
  exact Real.sqrt_sq (by linarith)

/-! ## Instantaneous derivative of Q after the kick -/

/-- Instantaneous dQ/dt in configuration A right after the kick: K s^4 with s = sin(d/2),
written as K s * s^3 so that it matches the form `K * s * r` of `rate_of` with r = s^3. -/
theorem kick_slope_A (K d : Real) :
    slope K d (Real.pi / 2) Real.pi (Real.pi + Real.pi / 2) = K * sin (d / 2) * sin (d / 2) ^ 3 := by
  -- at site 1 the two sine terms are cos d and -cos d, and at site 3 they are -1 and 1, so
  -- both sites have zero velocity. Sites 2 and 4 have velocities K (1 - cos d) and
  -- -K (1 - cos d), with weights -1 and 1 in dX and 0 in dY. Hence dX = -2 K (1 - cos d),
  -- dY = 0, and with X = cos d - 1 the slope (X dX + Y dY) / 8 is K (1 - cos d)^2 / 4
  have e : slope K d (Real.pi / 2) Real.pi (Real.pi + Real.pi / 2) = K * (1 - cos d) ^ 2 / 4 := by
    simp only [Discovery.Ring.slope, X, Y, dX, dY, vel, sin_sub, sin_add, cos_add, sin_pi, cos_pi,
      sin_pi_div_two, cos_pi_div_two]
    ring
  -- 1 - cos d = 2 s^2, so (1 - cos d)^2 / 4 = s^4
  rw [e, cos_half]
  ring

/-- Configuration B: dQ/dt = K s * (2 s (1 - s^2)), i.e. r_B = 2 s (1 - s^2). Apply `sin_sq_half` to
`one_B`, which gives dQ/dt = K * (sin d)^2 / 2. -/
theorem kick_slope_B (K d : Real) :
    slope K d Real.pi 0 Real.pi = K * sin (d / 2) * (2 * sin (d / 2) * (1 - sin (d / 2) ^ 2)) := by
  rw [one_B, sin_sq_half]
  ring

/-- Configuration C: dQ/dt = K s * (s (1 - s^2)), i.e. r_C = s (1 - s^2), half of B's. Apply
`sin_sq_half` to `one_C`, which gives dQ/dt = K * (sin d)^2 / 4. -/
theorem kick_slope_C (K d : Real) :
    slope K d 0 Real.pi Real.pi = K * sin (d / 2) * (sin (d / 2) * (1 - sin (d / 2) ^ 2)) := by
  rw [one_C, sin_sq_half]
  ring

/-! ## dR/dt along any flow through the kicked state -/

/-- If Q = (s/2)^2 with s > 0 and dQ/dt = K s r, then dR/dt = K r. -/
theorem rate_of {K t s r : Real} {a b c d : Real -> Real} (f : FlowAt K a b c d t)
    (hs : 0 < s) (hQ : Q (a t) (b t) (c t) (d t) = s ^ 2 / 4)
    (hq : slope K (a t) (b t) (c t) (d t) = K * s * r) :
    HasDerivAt (fun u => Real.sqrt (Q (a u) (b u) (c u) (d u))) (K * r) t := by
  -- Q is nonzero at t because s > 0, which is what the chain rule for sqrt needs
  have ne : Not (Q (a t) (b t) (c t) (d t) = 0) := by
    rw [hQ]
    positivity
  -- chain rule: (sqrt Q)' = Q' / (2 sqrt Q), with Q' given by `slope_eq`
  have h := (slope_eq f).sqrt ne
  have root : Real.sqrt (Q (a t) (b t) (c t) (d t)) = s / 2 := by
    rw [hQ, show s ^ 2 / 4 = (s / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  -- substitute Q' = K s r and sqrt Q = s/2: the quotient is K s r / (2 (s/2)) = K r
  rw [hq, root] at h
  convert h using 1
  field_simp

/-- sin(d/2) > 0 for 0 < d < 2 pi, since d/2 lies strictly between 0 and pi. -/
private theorem half_pos {d : Real} (h0 : 0 < d) (h1 : d < 2 * Real.pi) : 0 < sin (d / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Configuration A: at an instant when the ring equations hold and the phases in radians are
(d, pi/2, pi, 3 pi/2), dR/dt = K sin(d/2)^3, for 0 < d < 2 pi. -/
theorem rate_A {K t d : Real} {a b c e : Real -> Real} (f : FlowAt K a b c e t)
    (ha : a t = d) (hb : b t = Real.pi / 2) (hc : c t = Real.pi) (he : e t = Real.pi + Real.pi / 2)
    (h0 : 0 < d) (h1 : d < 2 * Real.pi) :
    HasDerivAt (fun u => Real.sqrt (Q (a u) (b u) (c u) (e u))) (K * sin (d / 2) ^ 3) t := by
  -- apply `rate_of` with s = sin(d/2); its two side goals are the Q and slope formulas
  apply rate_of f (half_pos h0 h1)
  . rw [ha, hb, hc, he, kick_Q_A]
  . rw [ha, hb, hc, he, kick_slope_A]

/-- Configuration B: at an instant when the ring equations hold and the phases in radians are
(d, pi, 0, pi), dR/dt = K * (2 s (1 - s^2)) with s = sin(d/2), for 0 < d < 2 pi. -/
theorem rate_B {K t d : Real} {a b c e : Real -> Real} (f : FlowAt K a b c e t)
    (ha : a t = d) (hb : b t = Real.pi) (hc : c t = 0) (he : e t = Real.pi)
    (h0 : 0 < d) (h1 : d < 2 * Real.pi) :
    HasDerivAt (fun u => Real.sqrt (Q (a u) (b u) (c u) (e u)))
      (K * (2 * sin (d / 2) * (1 - sin (d / 2) ^ 2))) t := by
  apply rate_of f (half_pos h0 h1)
  . rw [ha, hb, hc, he, kick_Q_B]
  . rw [ha, hb, hc, he, kick_slope_B]

/-- Configuration C: at an instant when the ring equations hold and the phases in radians are
(d, 0, pi, pi), dR/dt = K * (s (1 - s^2)) with s = sin(d/2), for 0 < d < 2 pi. -/
theorem rate_C {K t d : Real} {a b c e : Real -> Real} (f : FlowAt K a b c e t)
    (ha : a t = d) (hb : b t = 0) (hc : c t = Real.pi) (he : e t = Real.pi)
    (h0 : 0 < d) (h1 : d < 2 * Real.pi) :
    HasDerivAt (fun u => Real.sqrt (Q (a u) (b u) (c u) (e u)))
      (K * (sin (d / 2) * (1 - sin (d / 2) ^ 2))) t := by
  apply rate_of f (half_pos h0 h1)
  . rw [ha, hb, hc, he, kick_Q_C]
  . rw [ha, hb, hc, he, kick_slope_C]

/-- At 60 degrees the coherence and derivative formulas evaluate to R = 1/4
and K/8, 3K/4, 3K/8. The derivative statements themselves are `rate_A`,
`rate_B`, `rate_C`. -/
theorem sixty (K : Real) :
    sin (Real.pi / 3 / 2) / 2 = 1 / 4 /\ K * sin (Real.pi / 3 / 2) ^ 3 = K / 8 /\
      K * (2 * sin (Real.pi / 3 / 2) * (1 - sin (Real.pi / 3 / 2) ^ 2)) = 3 * K / 4 /\
      K * (sin (Real.pi / 3 / 2) * (1 - sin (Real.pi / 3 / 2) ^ 2)) = 3 * K / 8 := by
  -- d = 60 degrees gives sin(30 degrees) = 1/2; each claim is then arithmetic in K
  rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, sin_pi_div_six]
  refine And.intro (by norm_num) (And.intro (by ring) (And.intro (by ring) (by ring)))

/-! ## Worst-case separation and the optimal kick -/

/-- Coefficient of K in configuration A's coherence derivative, with s = sin(delta/2). Where
`rate_A` applies and K is nonzero, this equals (dR/dt)/K. -/
def rA (s : Real) : Real := s ^ 3
/-- Coefficient of K in configuration B's coherence derivative (`rate_B`). -/
def rB (s : Real) : Real := 2 * s * (1 - s ^ 2)
/-- Coefficient of K in configuration C's coherence derivative (`rate_C`). -/
def rC (s : Real) : Real := s * (1 - s ^ 2)

/-- Normalized gap: smallest pairwise separation of the three normalized
rates. Where the derivative formulas apply, the smallest separation between two actual
coherence derivatives is |K| times this gap. -/
def gap (s : Real) : Real := min (min |rB s - rC s| |rC s - rA s|) |rB s - rA s|

/-- On 0 <= s with 2 s^2 <= 1 (which holds for s = sin(d/2) when d is
between 0 and 90 degrees) the normalized gap is s - 2 s^3 (the A-C pair). -/
theorem gap_eq {s : Real} (h0 : 0 <= s) (h1 : 2 * s ^ 2 <= 1) : gap s = s - 2 * s ^ 3 := by
  -- with s >= 0 and 2 s^2 <= 1, p = s (1 - 2 s^2) and q = s^3 are both nonnegative. The
  -- differences rC - rA, rB - rC, rB - rA are p, p + q, 2 p + q, so all three are
  -- nonnegative, the absolute values drop, and the smallest is rC - rA = p. Each
  -- inequality is checked by `nlinarith` from p and q below.
  have p : 0 <= s * (1 - 2 * s ^ 2) := mul_nonneg h0 (by linarith)
  have q : 0 <= s ^ 3 := pow_nonneg h0 3
  unfold gap rA rB rC
  rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith),
    min_eq_left (le_trans (min_le_right _ _) (by nlinarith)), min_eq_right (by nlinarith)]
  ring

/-- s - 2 s^3 on s >= 0 is at most its value at 1/sqrt 6, with equality only
there. -/
theorem cubic_max {s : Real} (h0 : 0 <= s) :
    s - 2 * s ^ 3 <= 1 / Real.sqrt 6 - 2 * (1 / Real.sqrt 6) ^ 3 /\
      (s - 2 * s ^ 3 = 1 / Real.sqrt 6 - 2 * (1 / Real.sqrt 6) ^ 3 <-> s = 1 / Real.sqrt 6) := by
  -- set a = 1/sqrt 6; a^2 = 1/6 gives the factorization below, and a > 0 gives s + 2a > 0
  set a := 1 / Real.sqrt 6 with ha_def
  have ha : 0 < a := by positivity
  have ha2 : a ^ 2 = 1 / 6 := by
    rw [ha_def, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  -- factor the difference of the cubic values as (a - s)(1 - 2 (a^2 + a s + s^2)); with
  -- 1 = 6 a^2 the second factor is -2 (s - a)(s + 2a), which produces the square (s - a)^2
  have key : (a - 2 * a ^ 3) - (s - 2 * s ^ 3) = 2 * (s - a) ^ 2 * (s + 2 * a) := by
    linear_combination (-6 * (a - s)) * ha2
  have pos : 0 < s + 2 * a := by linarith
  -- bound: (s - a)^2 >= 0 and s + 2a > 0, so the right side of `key` is >= 0
  refine And.intro (by nlinarith [sq_nonneg (s - a)]) (Iff.intro (fun h => ?_) (fun h => by rw [h]))
  -- at equality 2 (s - a)^2 (s + 2a) = 0; since 2 > 0 and s + 2a >= 2a > 0, the factor
  -- (s - a)^2 must be 0, hence s = a
  have z : 2 * (s - a) ^ 2 * (s + 2 * a) = 0 := by linarith
  have z2 : (s - a) ^ 2 = 0 := by
    rcases mul_eq_zero.mp z with z | z
    . linarith
    . linarith
  linarith [pow_eq_zero_iff (two_ne_zero) |>.mp z2]

/-- The optimal kick angle arccos(2/3) has sin(delta/2) = 1/sqrt 6, lies in
(0, pi/2], and equals 2 arcsin(1/sqrt 6). -/
theorem opt_angle :
    sin (arccos (2 / 3) / 2) = 1 / Real.sqrt 6 /\ 0 < arccos (2 / 3) /\
      arccos (2 / 3) <= Real.pi / 2 /\ 2 * arcsin (1 / Real.sqrt 6) = arccos (2 / 3) := by
  -- arccos(2/3) is in (0, pi/2]: positive since 2/3 < 1, and at most arccos 0 = pi/2
  -- because arccos is decreasing and 2/3 >= 0
  have lo : 0 < arccos (2 / 3) := arccos_pos.mpr (by norm_num)
  have hi : arccos (2 / 3) <= Real.pi / 2 := by
    rw [<- arccos_zero]
    exact arccos_le_arccos (by norm_num : (0 : Real) <= 2 / 3)
  have hs : 0 < sin (arccos (2 / 3) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- write d = arccos(2/3) and s = sin(d/2); cos d = 2/3 and cos d = 1 - 2 s^2 give s^2 = 1/6
  have sq : sin (arccos (2 / 3) / 2) ^ 2 = 1 / 6 := by
    have := cos_half (arccos (2 / 3))
    rw [cos_arccos (by norm_num) (by norm_num)] at this
    linarith
  have six : 0 < Real.sqrt 6 := by positivity
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  -- s > 0 and s^2 = 1/6 force s = 1/sqrt 6: show (s sqrt 6)^2 = 1 with s sqrt 6 > 0
  have val : sin (arccos (2 / 3) / 2) = 1 / Real.sqrt 6 := by
    have prod : (sin (arccos (2 / 3) / 2) * Real.sqrt 6) ^ 2 = 1 := by
      rw [mul_pow, sq, h6]
      norm_num
    have : sin (arccos (2 / 3) / 2) * Real.sqrt 6 = 1 := by
      have p : 0 < sin (arccos (2 / 3) / 2) * Real.sqrt 6 := mul_pos hs six
      nlinarith
    field_simp
    linarith
  -- last claim: arcsin undoes sin on [-pi/2, pi/2], and d/2 lies there
  refine And.intro val (And.intro lo (And.intro hi ?_))
  rw [<- val, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  ring

/-- The source's optimization over kicks of 0 to 90 degrees: every angle in
[0, pi/2] has normalized gap at most that of arccos(2/3) (about 48.19
degrees), with equality exactly at arccos(2/3). This theorem states the
comparison and uniqueness; the exact maximum value 2/(3 sqrt 6) (about
0.2722) follows by evaluating the gap at the optimizer (`gap_eq`,
`opt_angle`). -/
theorem optimal_kick {d : Real} (h0 : 0 <= d) (h1 : d <= Real.pi / 2) :
    gap (sin (d / 2)) <= gap (sin (arccos (2 / 3) / 2)) /\
      (gap (sin (d / 2)) = gap (sin (arccos (2 / 3) / 2)) <-> d = arccos (2 / 3)) := by
  -- for e in [0, pi/2]: sin(e/2) >= 0, and 2 sin(e/2)^2 = 1 - cos e <= 1 since cos e >= 0,
  -- so `gap_eq` applies to every kick in the range
  have hpi := pi_pos
  have range (e : Real) (e0 : 0 <= e) (e1 : e <= Real.pi / 2) :
      0 <= sin (e / 2) /\ 2 * sin (e / 2) ^ 2 <= 1 := by
    refine And.intro (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) ?_
    have := cos_half e
    have := cos_nonneg_of_neg_pi_div_two_le_of_le (show -(Real.pi / 2) <= e by linarith) e1
    linarith
  -- replace both gaps by the cubic s - 2 s^3 (at s = sin(d/2) and at the optimal s)
  have A := opt_angle
  have rd := range d h0 h1
  have ro := range (arccos (2 / 3)) A.2.1.le A.2.2.1
  rw [gap_eq rd.1 rd.2, gap_eq ro.1 ro.2, A.1]
  have m := cubic_max rd.1
  refine And.intro m.1 (Iff.intro (fun h => ?_) (fun h => by rw [h, A.1]))
  -- write s = sin(d/2); equality gives s = 1/sqrt 6, so cos d = 1 - 2 s^2 = 2/3, and
  -- arccos undoes cos on [0, pi], which contains d
  have hs := m.2.mp h
  have hc : cos d = 2 / 3 := by
    rw [cos_half, hs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [<- hc, arccos_cos h0 (by linarith)]

end Connections.Track1B.RingKick
