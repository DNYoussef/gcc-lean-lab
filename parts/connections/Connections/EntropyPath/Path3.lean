import Connections.EntropyPath.FixedLaw

/-!
# The 3-vertex path at a fixed law: strictness above 8/R and two-sided bounds

Network: vertices 0 - 1 - 2, edge 0 joins 0 and 1 with conductance w1 > 0, edge 1 joins
1 and 2 with conductance w2 > 0. Resistance diameter R = 1/w1 + 1/w2 (`path_diameter`).
H, D and alpha(p) = `lawRate` are as in `FixedLaw.lean` (source definitions of
Discovery.Entropy, from the project's private entropy notes, not published).

Main results:
* `path_gain`: for every law p (no positivity needed) and every normalized density u,
  8 H(u) <= (1 - g) R D(u), with the explicit gain
  g = gain (p 1) w1 w2 = p_1 (w1 w2)^2 / (8 (w1 + w2)^4).
* `path_strict` (target b): for every full-support law, 8/R < alpha(p).
* `path_bounds` (target a, as two-sided bounds): for every full-support law and every h of
  positive variance, 8/((1 - g) R) <= alpha(p) <= 2 E(h) / Var_p(h).
* `symmetric_bounds`: w = (1, 1), p = (s, 1 - 2s, s): 8/((1 - (1-2s)/128) 2) <= alpha(p) <= 2/s.

Not proved: a closed form for alpha(p). The prior-art numerics (a private script, not published) give
alpha = 2/s at s = 1/3, 0.45, 0.49 (the upper bound here is attained there numerically) and
alpha < 2 gap for p = (0.1, 0.8, 0.1); none of that is formalized. The lower bound's gain g is
far from sharp (it is proportional to p_1 and tends to 0 as the middle mass vanishes, which is
the half-half regime where 8/R is approached).

Proof of the gain: with f = sqrt u, D >= 4 E(f) (`sqrt_bound`). If f_1 is the largest or
smallest value, the squared oscillation is at most f-differences across one edge, worth at
most max(1/w1, 1/w2) E(f). If f_1 lies between f_0 and f_2, the chord of x log x through the
endpoint values loses at least (G - m)(m - l)(G - l)/(2G) at the middle value (`chord_slack`,
strong convexity of x log x - x^2/(2G)), which sharpens the repo's binary inequality to
`three_point`; the path Cauchy-Schwarz loss (w1 x - w2 y)^2/(w1 w2) covers the rest
(`path_core`).

ASCII only.
-/

noncomputable section
namespace Connections.EntropyPath
open Real GK GK.EntropyMixing Discovery.Entropy

/-! ## Scalar part -/

/-- Strong-convexity chord bound for phi(x) = x log x on [l, G], l > 0. -/
theorem chord_slack {l m G : Real} (hl : 0 < l) (hlm : l <= m) (hmG : m <= G) :
    (G - l) * phi m + (G - m) * (m - l) * (G - l) / (2 * G) <=
      (m - l) * phi G + (G - m) * phi l := by
  have hG : 0 < G := lt_of_lt_of_le hl (le_trans hlm hmG)
  have hG0 : Ne G 0 := ne_of_gt hG
  rcases eq_or_lt_of_le (le_trans hlm hmG) with e | lt
  . have e1 : G - l = 0 := by linarith
    have e2 : m - l = 0 := by linarith
    have e3 : G - m = 0 := by linarith
    rw [e1, e2, e3]
    simp
  . have d : 0 < G - l := sub_pos.mpr lt
    have dne : Ne (G - l) 0 := ne_of_gt d
    have hd : forall x : Real, 0 < x ->
        HasDerivAt (fun t => t * log t - t^2 / (2*G)) (log x + 1 - x / G) x := by
      intro x hx
      have h1 := Real.hasDerivAt_mul_log (ne_of_gt hx)
      have h2 := (hasDerivAt_pow 2 x).div_const (2*G)
      have h3 := h1.sub h2
      refine h3.congr_deriv ?_
      first
        | (norm_num; done)
        | (norm_num; ring)
        | (field_simp; ring)
    have conv : ConvexOn Real (Set.Icc l G) (fun t => t * log t - t^2 / (2*G)) := by
      apply MonotoneOn.convexOn_of_deriv (convex_Icc l G)
      . intro x hx
        exact (hd x (lt_of_lt_of_le hl hx.1)).continuousAt.continuousWithinAt
      . intro x hx
        exact (hd x (lt_of_lt_of_le hl (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      . intro s hs t ht hst
        have s0 : 0 < s := lt_of_lt_of_le hl (interior_subset hs).1
        have t0 : 0 < t := lt_of_lt_of_le s0 hst
        have tG : t <= G := (interior_subset ht).2
        have t1 : Ne t 0 := ne_of_gt t0
        rw [(hd s s0).deriv, (hd t t0).deriv]
        have k := Real.one_sub_inv_le_log_of_pos (div_pos t0 s0)
        rw [Real.log_div (ne_of_gt t0) (ne_of_gt s0), inv_div] at k
        have q : (t - s) / G <= 1 - s / t := by
          have e1 : 1 - s / t = (t - s) / t := by field_simp <;> ring
          rw [e1]
          exact div_le_div_of_nonneg_left (sub_nonneg.mpr hst) t0 tG
        have e2 : (t - s) / G = t / G - s / G := sub_div t s G
        linarith
    have ha : 0 <= (m - l) / (G - l) := div_nonneg (sub_nonneg.mpr hlm) (le_of_lt d)
    have hb : 0 <= (G - m) / (G - l) := div_nonneg (sub_nonneg.mpr hmG) (le_of_lt d)
    have hab : (m - l) / (G - l) + (G - m) / (G - l) = 1 := by
      field_simp <;> ring
    have k := conv.2 (Set.right_mem_Icc.mpr (le_of_lt lt)) (Set.left_mem_Icc.mpr (le_of_lt lt))
      ha hb hab
    have pt : (m - l) / (G - l) * G + (G - m) / (G - l) * l = m := by
      field_simp <;> ring
    simp only [smul_eq_mul] at k
    rw [pt] at k
    have k2 := mul_le_mul_of_nonneg_left k (le_of_lt d)
    have e1 : (G - l) * ((m - l) / (G - l) * (G * log G - G^2 / (2*G)) +
        (G - m) / (G - l) * (l * log l - l^2 / (2*G))) =
        (m - l) * (G * log G) + (G - m) * (l * log l) -
          ((m - l) * G^2 + (G - m) * l^2) / (2*G) := by
      field_simp <;> ring
    have e3 : (G - l) * (m * log m - m^2 / (2*G)) =
        (G - l) * (m * log m) - (G - l) * m^2 / (2*G) := by ring
    have e4 : ((m - l) * G^2 + (G - m) * l^2) / (2*G) - (G - l) * m^2 / (2*G) =
        (G - m) * (m - l) * (G - l) / (2*G) := by
      field_simp <;> ring
    unfold phi
    linarith

/-- Three-atom entropy bound: the binary inequality `binary_strict` plus the chord loss at
the middle value. Values a >= b >= c > 0 with masses q0, q1, q2 and unit mean of squares. -/
theorem three_point {q0 q1 q2 a b c : Real} (h0 : 0 <= q0) (h1 : 0 <= q1) (h2 : 0 <= q2)
    (hq : q0 + q1 + q2 = 1) (hc : 0 < c) (hcb : c <= b) (hba : b <= a)
    (mass : q0 * a^2 + q1 * b^2 + q2 * c^2 = 1) :
    2 * (q0 * phi (a^2) + q1 * phi (b^2) + q2 * phi (c^2)) <=
      (a - c)^2 - q1 * ((a^2 - b^2) * (b^2 - c^2) / a^2) := by
  have ha : 0 < a := lt_of_lt_of_le hc (le_trans hcb hba)
  rcases eq_or_lt_of_le (le_trans hcb hba) with e | lt
  . have hb : b = a := le_antisymm hba (by rw [<- e]; exact hcb)
    rw [hb, e]
    rw [hb, e] at mass
    have a2 : a^2 = 1 := by linear_combination mass - a^2 * hq
    rw [a2]
    simp [phi]
  . have hl : 0 < c^2 := pow_pos hc 2
    have hlm : c^2 <= b^2 := by nlinarith
    have hmG : b^2 <= a^2 := by nlinarith
    have hlt : c^2 < a^2 := by nlinarith
    have cs := chord_slack hl hlm hmG
    have d : 0 < a^2 - c^2 := sub_pos.mpr hlt
    have dne : Ne (a^2 - c^2) 0 := ne_of_gt d
    have ha2 : Ne (a^2) 0 := ne_of_gt (pow_pos ha 2)
    have r0 : 0 <= (b^2 - c^2) / (a^2 - c^2) := div_nonneg (sub_nonneg.mpr hlm) (le_of_lt d)
    have r1 : (b^2 - c^2) / (a^2 - c^2) <= 1 := (div_le_one d).mpr (by linarith)
    have P0 : 0 <= q0 + q1 * ((b^2 - c^2) / (a^2 - c^2)) := add_nonneg h0 (mul_nonneg h1 r0)
    have Q0 : 0 <= q2 + q1 * (1 - (b^2 - c^2) / (a^2 - c^2)) :=
      add_nonneg h2 (mul_nonneg h1 (sub_nonneg.mpr r1))
    have PQ : (q0 + q1 * ((b^2 - c^2) / (a^2 - c^2))) +
        (q2 + q1 * (1 - (b^2 - c^2) / (a^2 - c^2))) = 1 := by linarith
    have rG : (b^2 - c^2) / (a^2 - c^2) * a^2 + (1 - (b^2 - c^2) / (a^2 - c^2)) * c^2 = b^2 := by
      field_simp <;> ring
    have avg : (q0 + q1 * ((b^2 - c^2) / (a^2 - c^2))) * a^2 +
        (q2 + q1 * (1 - (b^2 - c^2) / (a^2 - c^2))) * c^2 = 1 := by
      linear_combination mass + q1 * rG
    have bin := binary_strict P0 Q0 PQ hc lt
    rw [avg] at bin
    have phi1 : phi 1 = 0 := by simp [phi]
    rw [phi1] at bin
    have cs' : phi (b^2) + (a^2 - b^2) * (b^2 - c^2) / (2 * a^2) <=
        (b^2 - c^2) / (a^2 - c^2) * phi (a^2) + (1 - (b^2 - c^2) / (a^2 - c^2)) * phi (c^2) := by
      have e1 : (b^2 - c^2) / (a^2 - c^2) * phi (a^2) + (1 - (b^2 - c^2) / (a^2 - c^2)) * phi (c^2)
          = ((b^2 - c^2) * phi (a^2) + (a^2 - b^2) * phi (c^2)) / (a^2 - c^2) := by
        field_simp <;> ring
      have e2 : phi (b^2) + (a^2 - b^2) * (b^2 - c^2) / (2 * a^2) =
          ((a^2 - c^2) * phi (b^2) + (a^2 - b^2) * (b^2 - c^2) * (a^2 - c^2) / (2 * a^2)) /
            (a^2 - c^2) := by
        field_simp <;> ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right cs (le_of_lt d)
    have t := mul_le_mul_of_nonneg_left cs' h1
    have e3 : (a^2 - b^2) * (b^2 - c^2) / a^2 = 2 * ((a^2 - b^2) * (b^2 - c^2) / (2 * a^2)) := by
      ring
    rw [e3]
    linarith

/-- The gain: g = q (w1 w2)^2 / (8 (w1 + w2)^4). -/
def gain (q w1 w2 : Real) : Real := q * (w1 * w2)^2 / (8 * (w1 + w2)^4)

theorem gain_symm (q w1 w2 : Real) : gain q w2 w1 = gain q w1 w2 := by
  unfold gain
  ring

theorem gain_pos {q w1 w2 : Real} (hq : 0 < q) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < gain q w1 w2 := by
  unfold gain
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  exact div_pos (mul_pos hq (pow_pos (mul_pos hw1 hw2) 2)) (by positivity)

theorem gain_small {q w1 w2 : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) : gain q w1 w2 * (w1 + w2) <= w1 := by
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  have e : gain q w1 w2 * (w1 + w2) = q * (w1 * w2)^2 / (8 * (w1 + w2)^3) := by
    unfold gain
    field_simp <;> ring
  rw [e]
  refine ep_div_le (by positivity) ?_
  have h1 : w1 * w2^2 <= (w1 + w2) * (w1 + w2)^2 :=
    mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (le_of_lt s0)
  have h2 : (w1 * w2)^2 = w1 * (w1 * w2^2) := by ring
  have h3 : q * (w1 * w2)^2 <= (w1 * w2)^2 := mul_le_of_le_one_left (sq_nonneg _) hq1
  have h4 := mul_le_mul_of_nonneg_left h1 (le_of_lt hw1)
  have h5 : 0 < w1 * (w1 + w2)^3 := mul_pos hw1 (pow_pos s0 3)
  nlinarith

theorem gain_half {q w1 w2 : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) : gain q w1 w2 <= 1/2 := by
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  have a1 := gain_small hq0 hq1 hw1 hw2
  have a2 := gain_small hq0 hq1 hw2 hw1
  rw [gain_symm] at a2
  nlinarith

/-- Case f_1 extreme: one-edge oscillation bound with the gain. -/
theorem osc_core {q w1 w2 X Y : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) :
    X^2 + Y^2 <= (1 - gain q w1 w2) * (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) := by
  have a1 := gain_small hq0 hq1 hw1 hw2
  have a2 := gain_small hq0 hq1 hw2 hw1
  rw [gain_symm] at a2
  have w10 : Ne w1 0 := ne_of_gt hw1
  have w20 : Ne w2 0 := ne_of_gt hw2
  have e : (1 - gain q w1 w2) * (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) - (X^2 + Y^2) =
      X^2 * (w1 - gain q w1 w2 * (w1 + w2)) / w2 + Y^2 * (w2 - gain q w1 w2 * (w2 + w1)) / w1 := by
    field_simp <;> ring
  have t1 : 0 <= X^2 * (w1 - gain q w1 w2 * (w1 + w2)) / w2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (le_of_lt hw2)
  have t2 : 0 <= Y^2 * (w2 - gain q w1 w2 * (w2 + w1)) / w1 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (le_of_lt hw1)
  linarith

/-- The gain absorbs a loss controlled by L and M. -/
theorem gain_core {q w1 w2 X M L : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) (hM : 0 <= M)
    (hX : (w1 * w2 * X)^2 <= (w1 + w2)^2 * (2 * L^2 + 4 * (w1 + w2)^2 * M)) :
    gain q w1 w2 * X^2 <= q * M + L^2 / (2 * (w1 * w2)) := by
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  have k0 : 0 < w1 * w2 := mul_pos hw1 hw2
  have sne : Ne (w1 + w2) 0 := ne_of_gt s0
  have kne : Ne (w1 * w2) 0 := ne_of_gt k0
  have four : 4 * (w1 * w2) <= (w1 + w2)^2 := by nlinarith [sq_nonneg (w1 - w2)]
  have e1 : gain q w1 w2 * X^2 = q * (w1 * w2 * X)^2 / (8 * (w1 + w2)^4) := by
    unfold gain
    ring
  have step : q * (w1 * w2 * X)^2 / (8 * (w1 + w2)^4) <=
      q * ((w1 + w2)^2 * (2 * L^2 + 4 * (w1 + w2)^2 * M)) / (8 * (w1 + w2)^4) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hq0) (by positivity)
  have e3 : q * ((w1 + w2)^2 * (2 * L^2 + 4 * (w1 + w2)^2 * M)) / (8 * (w1 + w2)^4) =
      q * M / 2 + q * L^2 / (4 * (w1 + w2)^2) := by
    field_simp <;> ring
  have qk : q * (2 * (w1 * w2)) <= 4 * (w1 + w2)^2 := by
    have : q * (2 * (w1 * w2)) <= 1 * (2 * (w1 * w2)) :=
      mul_le_mul_of_nonneg_right hq1 (by positivity)
    nlinarith [sq_nonneg (w1 + w2)]
  have t : q * L^2 / (4 * (w1 + w2)^2) <= L^2 / (2 * (w1 * w2)) := by
    have e : L^2 / (2 * (w1 * w2)) - q * L^2 / (4 * (w1 + w2)^2) =
        L^2 * (4 * (w1 + w2)^2 - q * (2 * (w1 * w2))) / (8 * (w1 * w2) * (w1 + w2)^2) := by
      field_simp <;> ring
    have : 0 <= L^2 * (4 * (w1 + w2)^2 - q * (2 * (w1 * w2))) / (8 * (w1 * w2) * (w1 + w2)^2) :=
      div_nonneg (mul_nonneg (sq_nonneg L) (sub_nonneg.mpr qk)) (by positivity)
    linarith
  have qm := mul_nonneg hq0 hM
  linarith

/-- Case f_1 between f_0 and f_2 (a >= b >= c > 0, a at the vertex of edge w1). -/
theorem path_core {q w1 w2 a b c : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) (hc : 0 < c) (hcb : c <= b) (hba : b <= a) :
    (a - c)^2 - q * ((a^2 - b^2) * (b^2 - c^2) / a^2) <=
      (1 - gain q w1 w2) * (1/w1 + 1/w2) * (w1 * (a - b)^2 + w2 * (b - c)^2) := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have ane : Ne a 0 := ne_of_gt ha
  have x0 : 0 <= a - b := sub_nonneg.mpr hba
  have y0 : 0 <= b - c := sub_nonneg.mpr hcb
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  have k0 : 0 < w1 * w2 := mul_pos hw1 hw2
  have w10 : Ne w1 0 := ne_of_gt hw1
  have w20 : Ne w2 0 := ne_of_gt hw2
  have four : 4 * (w1 * w2) <= (w1 + w2)^2 := by nlinarith [sq_nonneg (w1 - w2)]
  have hT : (a - b) * (b - c) * b / a <= (a^2 - b^2) * (b^2 - c^2) / a^2 := by
    have e : (a - b) * (b - c) * b / a = (a - b) * (b - c) * b * a / a^2 := by
      field_simp <;> ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (sq_nonneg a)
    have key : (a^2 - b^2) * (b^2 - c^2) - (a - b) * (b - c) * b * a =
        (a - b) * (b - c) * (a * c + b^2 + b * c) := by ring
    have : 0 <= (a - b) * (b - c) * (a * c + b^2 + b * c) :=
      mul_nonneg (mul_nonneg x0 y0)
        (add_nonneg (add_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hc)) (sq_nonneg b))
          (mul_nonneg (le_of_lt hb) (le_of_lt hc)))
    linarith
  have hMn : 0 <= (a - b) * (b - c) * b / a :=
    div_nonneg (mul_nonneg (mul_nonneg x0 y0) (le_of_lt hb)) (le_of_lt ha)
  have k1 : 0 <= w1 * w2 * (a - c) := mul_nonneg (le_of_lt k0) (by linarith)
  have hX : (w1 * w2 * (a - c))^2 <= (w1 + w2)^2 *
      (2 * (w1 * (a - b) - w2 * (b - c))^2 + 4 * (w1 + w2)^2 * ((a - b) * (b - c) * b / a)) := by
    rcases le_total a (2 * b) with h | h
    . have xy : (a - b) * (b - c) <= 2 * ((a - b) * (b - c) * b / a) := by
        have e : 2 * ((a - b) * (b - c) * b / a) - (a - b) * (b - c) =
            (a - b) * (b - c) * (2 * b - a) / a := by
          field_simp <;> ring
        have : 0 <= (a - b) * (b - c) * (2 * b - a) / a :=
          div_nonneg (mul_nonneg (mul_nonneg x0 y0) (by linarith)) (le_of_lt ha)
        linarith
      have kx : w1 * w2 * (a - c) <= (w1 + w2) * (w1 * (a - b) + w2 * (b - c)) := by
        have d : (w1 + w2) * (w1 * (a - b) + w2 * (b - c)) - w1 * w2 * (a - c) =
            w1^2 * (a - b) + w2^2 * (b - c) := by ring
        have : 0 <= w1^2 * (a - b) + w2^2 * (b - c) :=
          add_nonneg (mul_nonneg (sq_nonneg _) x0) (mul_nonneg (sq_nonneg _) y0)
        linarith
      have sq := mul_self_le_mul_self k1 kx
      have id : ((w1 + w2) * (w1 * (a - b) + w2 * (b - c))) *
          ((w1 + w2) * (w1 * (a - b) + w2 * (b - c))) =
          (w1 + w2)^2 * ((w1 * (a - b) - w2 * (b - c))^2 + 4 * (w1 * w2) * ((a - b) * (b - c))) := by
        ring
      have p1 : 4 * (w1 * w2) * ((a - b) * (b - c)) <= (w1 + w2)^2 * ((a - b) * (b - c)) :=
        mul_le_mul_of_nonneg_right four (mul_nonneg x0 y0)
      have p2 : (w1 + w2)^2 * ((a - b) * (b - c)) <=
          (w1 + w2)^2 * (2 * ((a - b) * (b - c) * b / a)) :=
        mul_le_mul_of_nonneg_left xy (sq_nonneg _)
      have p3 := mul_nonneg (sq_nonneg (w1 + w2)) hMn
      have inner : (w1 * (a - b) - w2 * (b - c))^2 + 4 * (w1 * w2) * ((a - b) * (b - c)) <=
          2 * (w1 * (a - b) - w2 * (b - c))^2 + 4 * (w1 + w2)^2 * ((a - b) * (b - c) * b / a) := by
        nlinarith [sq_nonneg (w1 * (a - b) - w2 * (b - c))]
      have fin := mul_le_mul_of_nonneg_left inner (sq_nonneg (w1 + w2))
      linarith
    . have yy : (b - c)^2 <= 2 * ((a - b) * (b - c) * b / a) := by
        have e : 2 * ((a - b) * (b - c) * b / a) - (b - c)^2 =
            (b - c) * ((2 * (a - b) - a) * b + a * c) / a := by
          field_simp <;> ring
        have : 0 <= (b - c) * ((2 * (a - b) - a) * b + a * c) / a :=
          div_nonneg (mul_nonneg y0 (add_nonneg (mul_nonneg (by linarith) (le_of_lt hb))
            (mul_nonneg (le_of_lt ha) (le_of_lt hc)))) (le_of_lt ha)
        linarith
      have kx : w1 * w2 * (a - c) <=
          (w1 + w2) * ((w1 * (a - b) - w2 * (b - c)) + (w1 + w2) * (b - c)) := by
        have d : (w1 + w2) * ((w1 * (a - b) - w2 * (b - c)) + (w1 + w2) * (b - c)) -
            w1 * w2 * (a - c) = w1^2 * (a - c) := by ring
        have : 0 <= w1^2 * (a - c) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have sq := mul_self_le_mul_self k1 kx
      have id : ((w1 + w2) * ((w1 * (a - b) - w2 * (b - c)) + (w1 + w2) * (b - c))) *
          ((w1 + w2) * ((w1 * (a - b) - w2 * (b - c)) + (w1 + w2) * (b - c))) =
          (w1 + w2)^2 * ((w1 * (a - b) - w2 * (b - c)) + (w1 + w2) * (b - c))^2 := by ring
      have two : ((w1 * (a - b) - w2 * (b - c)) + (w1 + w2) * (b - c))^2 <=
          2 * (w1 * (a - b) - w2 * (b - c))^2 + 2 * ((w1 + w2)^2 * (b - c)^2) := by
        nlinarith [sq_nonneg ((w1 * (a - b) - w2 * (b - c)) - (w1 + w2) * (b - c))]
      have p2 : (w1 + w2)^2 * (b - c)^2 <= (w1 + w2)^2 * (2 * ((a - b) * (b - c) * b / a)) :=
        mul_le_mul_of_nonneg_left yy (sq_nonneg _)
      have inner : ((w1 * (a - b) - w2 * (b - c)) + (w1 + w2) * (b - c))^2 <=
          2 * (w1 * (a - b) - w2 * (b - c))^2 + 4 * (w1 + w2)^2 * ((a - b) * (b - c) * b / a) := by
        linarith
      have fin := mul_le_mul_of_nonneg_left inner (sq_nonneg (w1 + w2))
      linarith
  have G := gain_core hq0 hq1 hw1 hw2 hMn hX
  have hT' := mul_le_mul_of_nonneg_left hT hq0
  have g1 := gain_half hq0 hq1 hw1 hw2
  have RE : (1/w1 + 1/w2) * (w1 * (a - b)^2 + w2 * (b - c)^2) =
      (a - c)^2 + (w1 * (a - b) - w2 * (b - c))^2 / (w1 * w2) := by
    field_simp <;> ring
  have Lk : 0 <= (w1 * (a - b) - w2 * (b - c))^2 / (w1 * w2) :=
    div_nonneg (sq_nonneg _) (le_of_lt k0)
  have half : (w1 * (a - b) - w2 * (b - c))^2 / (2 * (w1 * w2)) =
      (1/2) * ((w1 * (a - b) - w2 * (b - c))^2 / (w1 * w2)) := by
    ring
  have prodg := mul_le_mul_of_nonneg_right g1 Lk
  have goal_eq : (1 - gain q w1 w2) * (1/w1 + 1/w2) * (w1 * (a - b)^2 + w2 * (b - c)^2) =
      (1 - gain q w1 w2) * ((a - c)^2 + (w1 * (a - b) - w2 * (b - c))^2 / (w1 * w2)) := by
    rw [<- RE]
    ring
  rw [goal_eq]
  linarith

/-! ## The 3-vertex path network -/

/-- Tails of the two edges: edge 0 is 0 - 1, edge 1 is 1 - 2. -/
def pathA : Fin 2 -> Fin 3 := ![0, 1]
/-- Heads of the two edges. -/
def pathB : Fin 2 -> Fin 3 := ![1, 2]
/-- Conductances w1 (edge 0 - 1) and w2 (edge 1 - 2). -/
def pathW (w1 w2 : Real) : Fin 2 -> Real := ![w1, w2]

theorem pathW_nonneg {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    forall e, 0 <= pathW w1 w2 e := by
  intro e
  fin_cases e <;> simp [pathW, le_of_lt hw1, le_of_lt hw2]

theorem path_energy (w1 w2 : Real) (h : Fin 3 -> Real) :
    energy pathA pathB (pathW w1 w2) h = w1 * (h 0 - h 1)^2 + w2 * (h 1 - h 2)^2 := by
  unfold energy
  rw [Fin.sum_univ_two]
  rfl

theorem fin3 (f : Fin 3 -> Real) (k : Fin 3) : f k = f 0 \/ f k = f 1 \/ f k = f 2 := by
  fin_cases k <;> simp

/-- When f_1 is the largest or the smallest value, every squared difference is at most
the sum of the two edge squares. -/
theorem osc_three (f : Fin 3 -> Real) (hint : 0 <= (f 0 - f 1) * (f 2 - f 1)) (i j : Fin 3) :
    (f i - f j)^2 <= (f 0 - f 1)^2 + (f 1 - f 2)^2 := by
  have s1 := sq_nonneg (f 0 - f 1)
  have s2 := sq_nonneg (f 1 - f 2)
  rcases fin3 f i with hi | hi | hi <;> rcases fin3 f j with hj | hj | hj <;>
    rw [hi, hj] <;> linarith

theorem path_connected {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    Connected pathA pathB (pathW w1 w2) := by
  have e01 : adjacent pathA pathB (pathW w1 w2) 0 1 :=
    Exists.intro 0 (And.intro hw1 (Or.inl (And.intro rfl rfl)))
  have e10 : adjacent pathA pathB (pathW w1 w2) 1 0 :=
    Exists.intro 0 (And.intro hw1 (Or.inr (And.intro rfl rfl)))
  have e12 : adjacent pathA pathB (pathW w1 w2) 1 2 :=
    Exists.intro 1 (And.intro hw2 (Or.inl (And.intro rfl rfl)))
  have e21 : adjacent pathA pathB (pathW w1 w2) 2 1 :=
    Exists.intro 1 (And.intro hw2 (Or.inr (And.intro rfl rfl)))
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact Relation.ReflTransGen.refl
    | exact Relation.ReflTransGen.single e01
    | exact Relation.ReflTransGen.single e10
    | exact Relation.ReflTransGen.single e12
    | exact Relation.ReflTransGen.single e21
    | exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single e01) e12
    | exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single e21) e10

/-- Pair bounds on the path: X^2, Y^2, (X+Y)^2 <= R (w1 X^2 + w2 Y^2). -/
theorem path_pairs {w1 w2 X Y : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    X^2 <= (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) /\
    Y^2 <= (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) /\
    (X + Y)^2 <= (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) := by
  have w10 : Ne w1 0 := ne_of_gt hw1
  have w20 : Ne w2 0 := ne_of_gt hw2
  have o := osc_core (q := 0) (X := X) (Y := Y) (le_refl 0) zero_le_one hw1 hw2
  have g0 : gain 0 w1 w2 = 0 := by simp [gain]
  rw [g0, sub_zero, one_mul] at o
  have e : (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) - (X + Y)^2 =
      (w1 * X - w2 * Y)^2 / (w1 * w2) := by
    field_simp <;> ring
  have t : 0 <= (w1 * X - w2 * Y)^2 / (w1 * w2) :=
    div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hw1 hw2))
  refine And.intro ?_ (And.intro ?_ ?_)
  . nlinarith [sq_nonneg Y]
  . nlinarith [sq_nonneg X]
  . linarith

/-- The resistance diameter of the path is the series resistance 1/w1 + 1/w2. -/
theorem path_diameter {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    diameter pathA pathB (pathW w1 w2) = 1/w1 + 1/w2 := by
  have spec := diameter_spec (pathW_nonneg hw1 hw2) (path_connected hw1 hw2)
  have ctrl : Controls pathA pathB (pathW w1 w2) (1/w1 + 1/w2) := by
    intro h i j
    rw [path_energy]
    have c := path_pairs (X := h 0 - h 1) (Y := h 1 - h 2) hw1 hw2
    have c1 := c.1
    have c2 := c.2.1
    have c3 := c.2.2
    rcases fin3 h i with hi | hi | hi <;> rcases fin3 h j with hj | hj | hj <;>
      rw [hi, hj] <;> nlinarith [sq_nonneg (h 0 - h 1)]
  have upper := (spec.2 _).mp ctrl
  have lower : 1/w1 + 1/w2 <= diameter pathA pathB (pathW w1 w2) := by
    have c := (spec.2 _).mpr le_rfl
    have t := c ![1/w1 + 1/w2, 1/w2, 0] 0 2
    rw [path_energy] at t
    have v0 : (![1/w1 + 1/w2, 1/w2, 0] : Fin 3 -> Real) 0 = 1/w1 + 1/w2 := rfl
    have v1 : (![1/w1 + 1/w2, 1/w2, 0] : Fin 3 -> Real) 1 = 1/w2 := rfl
    have v2 : (![1/w1 + 1/w2, 1/w2, 0] : Fin 3 -> Real) 2 = 0 := rfl
    rw [v0, v1, v2] at t
    have w10 : Ne w1 0 := ne_of_gt hw1
    have w20 : Ne w2 0 := ne_of_gt hw2
    have eE : w1 * (1/w1 + 1/w2 - 1/w2)^2 + w2 * (1/w2 - 0)^2 = 1/w1 + 1/w2 := by
      field_simp <;> ring
    rw [eE] at t
    have R0 : 0 < 1/w1 + 1/w2 := by positivity
    nlinarith
  exact le_antisymm upper lower

/-- Target (b) core: for every law p and normalized density u on the path,
8 H(u) <= (1 - g) R D(u) with g = gain (p 1) w1 w2. -/
theorem path_gain {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) {p : Fin 3 -> Real}
    {u : Fin 3 -> Pos} (h : Normalized Finset.univ p u) :
    8 * entropy Finset.univ p u <=
      (1 - gain (p 1) w1 w2) * (1/w1 + 1/w2) * prod pathA pathB (pathW w1 w2) u := by
  have sb := sqrt_bound pathA pathB (pathW_nonneg hw1 hw2) u
  have fsq0 : forall i, Real.sqrt (u i).val ^ 2 = (u i).val :=
    fun i => Real.sq_sqrt (le_of_lt (u i).property)
  have fpos0 : forall i, 0 < Real.sqrt (u i).val := fun i => Real.sqrt_pos.mpr (u i).property
  generalize hf : (fun i => Real.sqrt (u i).val) = f at sb
  have fi : forall i, Real.sqrt (u i).val = f i := fun i => by rw [<- hf]
  have fsq : forall i, f i ^ 2 = (u i).val := fun i => by rw [<- fi]; exact fsq0 i
  have fpos : forall i, 0 < f i := fun i => by rw [<- fi]; exact fpos0 i
  rw [path_energy] at sb
  have p0 : 0 <= p 0 := h.nonneg 0 (Finset.mem_univ 0)
  have p1 : 0 <= p 1 := h.nonneg 1 (Finset.mem_univ 1)
  have p2 : 0 <= p 2 := h.nonneg 2 (Finset.mem_univ 2)
  have hs : p 0 + p 1 + p 2 = 1 := by
    have t := h.prob
    rw [Fin.sum_univ_three] at t
    exact t
  have hm : p 0 * f 0^2 + p 1 * f 1^2 + p 2 * f 2^2 = 1 := by
    have t := h.mass
    rw [Fin.sum_univ_three] at t
    rw [fsq, fsq, fsq]
    exact t
  have hH : entropy Finset.univ p u =
      p 0 * phi (f 0^2) + p 1 * phi (f 1^2) + p 2 * phi (f 2^2) := by
    rw [fsq, fsq, fsq]
    unfold entropy phi
    rw [Fin.sum_univ_three]
  have q1 : p 1 <= 1 := by linarith
  have key : 2 * entropy Finset.univ p u <=
      (1 - gain (p 1) w1 w2) * (1/w1 + 1/w2) * (w1 * (f 0 - f 1)^2 + w2 * (f 1 - f 2)^2) := by
    rcases le_total (f 1) (f 0) with a10 | a01 <;> rcases le_total (f 2) (f 1) with a21 | a12
    . have t1 := three_point p0 p1 p2 hs (fpos 2) a21 a10 hm
      have t2 := path_core p1 q1 hw1 hw2 (fpos 2) a21 a10
      rw [hH]
      linarith
    . have o := osc_core (X := f 0 - f 1) (Y := f 1 - f 2) p1 q1 hw1 hw2
      have hint := mul_nonneg (sub_nonneg.mpr a10) (sub_nonneg.mpr a12)
      have e := entropy_le_half_osc (A := (f 0 - f 1)^2 + (f 1 - f 2)^2) h
        (fun i _ j _ => by rw [fi, fi]; exact osc_three f hint i j)
      linarith
    . have o := osc_core (X := f 0 - f 1) (Y := f 1 - f 2) p1 q1 hw1 hw2
      have hint0 := mul_nonneg (sub_nonneg.mpr a01) (sub_nonneg.mpr a21)
      have hint : 0 <= (f 0 - f 1) * (f 2 - f 1) := by linarith
      have e := entropy_le_half_osc (A := (f 0 - f 1)^2 + (f 1 - f 2)^2) h
        (fun i _ j _ => by rw [fi, fi]; exact osc_three f hint i j)
      linarith
    . have t1 := three_point p2 p1 p0 (by linarith) (fpos 0) a01 a12 (by linarith)
      have t2 := path_core (w1 := w2) (w2 := w1) p1 q1 hw2 hw1 (fpos 0) a01 a12
      rw [gain_symm] at t2
      calc 2 * entropy Finset.univ p u =
            2 * (p 2 * phi (f 2^2) + p 1 * phi (f 1^2) + p 0 * phi (f 0^2)) := by
              rw [hH]
              ring
        _ <= _ := t1
        _ <= _ := t2
        _ = _ := by ring
  have c0 : 0 <= (1 - gain (p 1) w1 w2) * (1/w1 + 1/w2) :=
    mul_nonneg (by linarith [gain_half p1 q1 hw1 hw2]) (by positivity)
  have m := mul_le_mul_of_nonneg_left sb c0
  nlinarith

/-- Two-sided bounds at a fixed full-support law (target a). -/
theorem path_bounds {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) {p : Fin 3 -> Real}
    (hp : forall k, 0 < p k) (hs : Finset.univ.sum p = 1) (h : Fin 3 -> Real)
    (hv : 0 < variance Finset.univ p h) :
    8 / ((1 - gain (p 1) w1 w2) * (1/w1 + 1/w2)) <= lawRate pathA pathB (pathW w1 w2) p /\
    lawRate pathA pathB (pathW w1 w2) p <=
      2 * (w1 * (h 0 - h 1)^2 + w2 * (h 1 - h 2)^2) / variance Finset.univ p h := by
  have q1 : p 1 <= 1 := by
    have t := hs
    rw [Fin.sum_univ_three] at t
    linarith [hp 0, hp 2]
  have g1 := gain_half (le_of_lt (hp 1)) q1 hw1 hw2
  have C0 : 0 < (1 - gain (p 1) w1 w2) * (1/w1 + 1/w2) :=
    mul_pos (by linarith) (by positivity)
  have ne := lawRates_nonempty (a := pathA) (b := pathB) (pathW_nonneg hw1 hw2)
    (fun k => le_of_lt (hp k)) hs hv
  refine And.intro ?_ ?_
  . exact lawRate_ge C0 ne (fun u m => path_gain hw1 hw2 m)
  . have t := lawRate_le (a := pathA) (b := pathB) (pathW_nonneg hw1 hw2)
      (fun k => le_of_lt (hp k)) hs h hv
    rw [path_energy] at t
    exact t

/-- Target (b): at every full-support law the best rate is strictly above 8/R. -/
theorem path_strict {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) {p : Fin 3 -> Real}
    (hp : forall k, 0 < p k) (hs : Finset.univ.sum p = 1) :
    8 / diameter pathA pathB (pathW w1 w2) < lawRate pathA pathB (pathW w1 w2) p := by
  have hv : 0 < variance Finset.univ p ![0, 0, 1] := variance_pos hp (i := 0) (j := 2) (by simp)
  have lo := (path_bounds hw1 hw2 hp hs _ hv).1
  rw [path_diameter hw1 hw2]
  refine lt_of_lt_of_le ?_ lo
  have q1 : p 1 <= 1 := by
    have t := hs
    rw [Fin.sum_univ_three] at t
    linarith [hp 0, hp 2]
  have g0 := gain_pos (hp 1) hw1 hw2
  have g1 := gain_half (le_of_lt (hp 1)) q1 hw1 hw2
  have R0 : 0 < 1/w1 + 1/w2 := by positivity
  refine div_lt_div_of_pos_left (by norm_num) (mul_pos (by linarith) R0) ?_
  nlinarith

/-- Instance: unit conductances and the symmetric law (s, 1 - 2s, s), 0 < s < 1/2.
Lower bound from `path_gain` (gain (1-2s)/128), upper bound 2/s from h = (1, 0, -1)
(the prior-art numerics report alpha = 2/s at s = 1/3, 0.45, 0.49; not proved here). -/
theorem symmetric_bounds {s : Real} (h0 : 0 < s) (h1 : s < 1/2) :
    8 / ((1 - (1 - 2*s)/128) * 2) <= lawRate pathA pathB (pathW 1 1) ![s, 1 - 2*s, s] /\
    lawRate pathA pathB (pathW 1 1) ![s, 1 - 2*s, s] <= 2 / s := by
  have v0 : (![s, 1 - 2*s, s] : Fin 3 -> Real) 0 = s := rfl
  have v1 : (![s, 1 - 2*s, s] : Fin 3 -> Real) 1 = 1 - 2*s := rfl
  have v2 : (![s, 1 - 2*s, s] : Fin 3 -> Real) 2 = s := rfl
  have z0 : (![1, 0, -1] : Fin 3 -> Real) 0 = 1 := rfl
  have z1 : (![1, 0, -1] : Fin 3 -> Real) 1 = 0 := rfl
  have z2 : (![1, 0, -1] : Fin 3 -> Real) 2 = -1 := rfl
  have hp : forall k, 0 < (![s, 1 - 2*s, s] : Fin 3 -> Real) k := by
    intro k
    rcases fin3 (![s, 1 - 2*s, s] : Fin 3 -> Real) k with hk | hk | hk
    . rw [hk, v0]
      exact h0
    . rw [hk, v1]
      linarith
    . rw [hk, v2]
      exact h0
  have hs : Finset.univ.sum (![s, 1 - 2*s, s] : Fin 3 -> Real) = 1 := by
    rw [Fin.sum_univ_three, v0, v1, v2]
    ring
  have hvar : variance Finset.univ (![s, 1 - 2*s, s] : Fin 3 -> Real) ![1, 0, -1] = 2 * s := by
    unfold variance mean
    simp only [Fin.sum_univ_three, v0, v1, v2, z0, z1, z2]
    ring
  have hv : 0 < variance Finset.univ (![s, 1 - 2*s, s] : Fin 3 -> Real) ![1, 0, -1] := by
    rw [hvar]
    linarith
  have b := path_bounds (w1 := 1) (w2 := 1) one_pos one_pos hp hs _ hv
  have gp : gain ((![s, 1 - 2*s, s] : Fin 3 -> Real) 1) 1 1 = (1 - 2*s)/128 := by
    rw [v1]
    unfold gain
    norm_num
  have sne : Ne s 0 := ne_of_gt h0
  refine And.intro (le_trans (le_of_eq ?_) b.1) (le_trans b.2 (le_of_eq ?_))
  . rw [gp]
    norm_num
  . rw [hvar, z0, z1, z2]
    field_simp <;> ring

end Connections.EntropyPath
