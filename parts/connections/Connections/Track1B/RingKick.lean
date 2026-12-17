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
maximized at s = 1/sqrt 6, or about 48.19 degrees. The notes say the scheme assumes a known coupling
strength and the three specified candidate configurations.

Model: `Discovery.Ring` (dtheta_i/dt = K times the sum of sin(theta_j -
theta_i) over the two ring neighbours; `Q` is R^2 and `slope` is dQ/dt along
any flow, `slope_eq`). Here R = sqrt Q. The claims are correct as stated:
R = sin(delta/2)/2 after the kick, dR/dt = K r with the three r above (for
0 < delta < 2 pi), and on 0 <= delta <= pi/2 the normalized gap is
s - 2 s^3, maximized exactly at delta = arccos(2/3) = 2 arcsin(1/sqrt 6)
(about 48.19 degrees); evaluating the gap there gives 2/(3 sqrt 6) (about
0.2722). The normalized gap is a separation of the rates divided by K: the
minimum separation of the actual derivatives is |K| times it, so
discrimination needs known, nonzero coupling (at K = 0 all three derivatives
vanish). The source's error cutoffs 0.1121 (30 degrees) and 0.1361 (optimum)
are rounded-up approximations of half the normalized gap, about 0.112071934
and 0.136082763; a guaranteed discrimination needs absolute slope error
strictly below half the actual gap.
`Discovery.Ring` supplies `one_B`, `one_C` and `slope_eq`, and separately
verifies a two-site pulse readout; this file adds the source's one-site kick
slope protocol.

References (checked 2026-12-16 at the arXiv abstract page).

* The Kuramoto model on networks and its order parameter: F. A. Rodrigues,
  T. K. D. M. Peron, P. Ji, J. Kurths, "The Kuramoto model in complex
  networks", Physics Reports 610 (2016) 1-98, arXiv:1511.07139,
  doi:10.1016/j.physrep.2015.10.008 (review).
* The kick protocol and its optimal angle come from the private source notes;
  we did not search the experiment-design literature for them.
-/

noncomputable section

namespace Connections.Track1B.RingKick

open Real Discovery.Ring

private theorem cos_half (d : Real) : cos d = 1 - 2 * sin (d / 2) ^ 2 := by
  conv_lhs => rw [show d = 2 * (d / 2) by ring]
  rw [cos_two_mul]
  linarith [sin_sq_add_cos_sq (d / 2)]

private theorem sin_sq_half (d : Real) :
    sin d ^ 2 = 4 * sin (d / 2) ^ 2 * (1 - sin (d / 2) ^ 2) := by
  conv_lhs => rw [show d = 2 * (d / 2) by ring]
  rw [sin_two_mul]
  linear_combination 4 * sin (d / 2) ^ 2 * cos_sq' (d / 2)

/-! ## Coherence immediately after the kick (first site advanced by d) -/

theorem kick_Q_A (d : Real) : Q d (Real.pi / 2) Real.pi (Real.pi + Real.pi / 2) = sin (d / 2) ^ 2 / 4 := by
  simp only [Q, X, Y, sin_add, cos_add, sin_pi, cos_pi, sin_pi_div_two, cos_pi_div_two]
  linear_combination (1 / 16) * sin_sq_add_cos_sq d - (1 / 8) * cos_half d

theorem kick_Q_B (d : Real) : Q d Real.pi 0 Real.pi = sin (d / 2) ^ 2 / 4 := by
  simp only [Q, X, Y, sin_pi, cos_pi, sin_zero, cos_zero]
  linear_combination (1 / 16) * sin_sq_add_cos_sq d - (1 / 8) * cos_half d

theorem kick_Q_C (d : Real) : Q d 0 Real.pi Real.pi = sin (d / 2) ^ 2 / 4 := by
  simp only [Q, X, Y, sin_pi, cos_pi, sin_zero, cos_zero]
  linear_combination (1 / 16) * sin_sq_add_cos_sq d - (1 / 8) * cos_half d

/-- R = sqrt Q = sin(d/2)/2 for a kick angle in [0, 2 pi]. -/
theorem kick_R {d : Real} (h0 : 0 <= d) (h1 : d <= 2 * Real.pi) :
    Real.sqrt (sin (d / 2) ^ 2 / 4) = sin (d / 2) / 2 := by
  have hs : 0 <= sin (d / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [show sin (d / 2) ^ 2 / 4 = (sin (d / 2) / 2) ^ 2 by ring]
  exact Real.sqrt_sq (by linarith)

/-! ## Instantaneous derivative of Q after the kick -/

theorem kick_slope_A (K d : Real) :
    slope K d (Real.pi / 2) Real.pi (Real.pi + Real.pi / 2) = K * sin (d / 2) * sin (d / 2) ^ 3 := by
  have e : slope K d (Real.pi / 2) Real.pi (Real.pi + Real.pi / 2) = K * (1 - cos d) ^ 2 / 4 := by
    simp only [Discovery.Ring.slope, X, Y, dX, dY, vel, sin_sub, sin_add, cos_add, sin_pi, cos_pi,
      sin_pi_div_two, cos_pi_div_two]
    ring
  rw [e, cos_half]
  ring

theorem kick_slope_B (K d : Real) :
    slope K d Real.pi 0 Real.pi = K * sin (d / 2) * (2 * sin (d / 2) * (1 - sin (d / 2) ^ 2)) := by
  rw [one_B, sin_sq_half]
  ring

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
  have ne : Not (Q (a t) (b t) (c t) (d t) = 0) := by
    rw [hQ]
    positivity
  have h := (slope_eq f).sqrt ne
  have root : Real.sqrt (Q (a t) (b t) (c t) (d t)) = s / 2 := by
    rw [hQ, show s ^ 2 / 4 = (s / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [hq, root] at h
  convert h using 1
  field_simp

private theorem half_pos {d : Real} (h0 : 0 < d) (h1 : d < 2 * Real.pi) : 0 < sin (d / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem rate_A {K t d : Real} {a b c e : Real -> Real} (f : FlowAt K a b c e t)
    (ha : a t = d) (hb : b t = Real.pi / 2) (hc : c t = Real.pi) (he : e t = Real.pi + Real.pi / 2)
    (h0 : 0 < d) (h1 : d < 2 * Real.pi) :
    HasDerivAt (fun u => Real.sqrt (Q (a u) (b u) (c u) (e u))) (K * sin (d / 2) ^ 3) t := by
  apply rate_of f (half_pos h0 h1)
  . rw [ha, hb, hc, he, kick_Q_A]
  . rw [ha, hb, hc, he, kick_slope_A]

theorem rate_B {K t d : Real} {a b c e : Real -> Real} (f : FlowAt K a b c e t)
    (ha : a t = d) (hb : b t = Real.pi) (hc : c t = 0) (he : e t = Real.pi)
    (h0 : 0 < d) (h1 : d < 2 * Real.pi) :
    HasDerivAt (fun u => Real.sqrt (Q (a u) (b u) (c u) (e u)))
      (K * (2 * sin (d / 2) * (1 - sin (d / 2) ^ 2))) t := by
  apply rate_of f (half_pos h0 h1)
  . rw [ha, hb, hc, he, kick_Q_B]
  . rw [ha, hb, hc, he, kick_slope_B]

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
  rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, sin_pi_div_six]
  refine And.intro (by norm_num) (And.intro (by ring) (And.intro (by ring) (by ring)))

/-! ## Worst-case separation and the optimal kick -/

/-- The three normalized rates as functions of s = sin(delta/2). -/
def rA (s : Real) : Real := s ^ 3
def rB (s : Real) : Real := 2 * s * (1 - s ^ 2)
def rC (s : Real) : Real := s * (1 - s ^ 2)

/-- Normalized gap: smallest pairwise separation of the three normalized
rates. The actual derivatives are separated by |K| times this. -/
def gap (s : Real) : Real := min (min |rB s - rC s| |rC s - rA s|) |rB s - rA s|

/-- On 0 <= s with 2 s^2 <= 1 (which holds for s = sin(d/2) when d is
between 0 and 90 degrees) the normalized gap is s - 2 s^3 (the A-C pair). -/
theorem gap_eq {s : Real} (h0 : 0 <= s) (h1 : 2 * s ^ 2 <= 1) : gap s = s - 2 * s ^ 3 := by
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
  set a := 1 / Real.sqrt 6 with ha_def
  have ha : 0 < a := by positivity
  have ha2 : a ^ 2 = 1 / 6 := by
    rw [ha_def, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have key : (a - 2 * a ^ 3) - (s - 2 * s ^ 3) = 2 * (s - a) ^ 2 * (s + 2 * a) := by
    linear_combination (-6 * (a - s)) * ha2
  have pos : 0 < s + 2 * a := by linarith
  refine And.intro (by nlinarith [sq_nonneg (s - a)]) (Iff.intro (fun h => ?_) (fun h => by rw [h]))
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
  have lo : 0 < arccos (2 / 3) := arccos_pos.mpr (by norm_num)
  have hi : arccos (2 / 3) <= Real.pi / 2 := by
    rw [<- arccos_zero]
    exact arccos_le_arccos (by norm_num : (0 : Real) <= 2 / 3)
  have hs : 0 < sin (arccos (2 / 3) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sq : sin (arccos (2 / 3) / 2) ^ 2 = 1 / 6 := by
    have := cos_half (arccos (2 / 3))
    rw [cos_arccos (by norm_num) (by norm_num)] at this
    linarith
  have six : 0 < Real.sqrt 6 := by positivity
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have val : sin (arccos (2 / 3) / 2) = 1 / Real.sqrt 6 := by
    have prod : (sin (arccos (2 / 3) / 2) * Real.sqrt 6) ^ 2 = 1 := by
      rw [mul_pow, sq, h6]
      norm_num
    have : sin (arccos (2 / 3) / 2) * Real.sqrt 6 = 1 := by
      have p : 0 < sin (arccos (2 / 3) / 2) * Real.sqrt 6 := mul_pos hs six
      nlinarith
    field_simp
    linarith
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
  have hpi := pi_pos
  have range (e : Real) (e0 : 0 <= e) (e1 : e <= Real.pi / 2) :
      0 <= sin (e / 2) /\ 2 * sin (e / 2) ^ 2 <= 1 := by
    refine And.intro (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) ?_
    have := cos_half e
    have := cos_nonneg_of_neg_pi_div_two_le_of_le (show -(Real.pi / 2) <= e by linarith) e1
    linarith
  have A := opt_angle
  have rd := range d h0 h1
  have ro := range (arccos (2 / 3)) A.2.1.le A.2.2.1
  rw [gap_eq rd.1 rd.2, gap_eq ro.1 ro.2, A.1]
  have m := cubic_max rd.1
  refine And.intro m.1 (Iff.intro (fun h => ?_) (fun h => by rw [h, A.1]))
  have hs := m.2.mp h
  have hc : cos d = 2 / 3 := by
    rw [cos_half, hs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [<- hc, arccos_cos h0 (by linarith)]

end Connections.Track1B.RingKick
