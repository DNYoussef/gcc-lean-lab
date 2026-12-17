import Connections.EntropyPath.FixedLaw

/-!
# The 3-vertex path at a fixed law: strictness above 8/R and two-sided bounds

Network: vertices 0 - 1 - 2, edge 0 joins 0 and 1 with conductance w1 > 0, edge 1 joins
1 and 2 with conductance w2 > 0. Resistance diameter R = 1/w1 + 1/w2 (`path_diameter`).
A normalized density u is positive with p-mean one. Its entropy H(u) is the p-weighted sum of
u_i log u_i; its dissipation D(u) sums w_e (u_i - u_j)(log u_i - log u_j) over edges e = (i, j);
alpha(p) = `lawRate` is Lean's `sInf` of the quotients D(u)/H(u) over normalized u with H(u) > 0
(for a point-mass law that set is empty and `sInf` returns 0; for the full-support laws below it
is nonempty and bounded below, so alpha(p) is its greatest lower bound). These are the
definitions of `FixedLaw.lean` (source definitions of Discovery.Entropy, from the project's
private entropy notes, not published).

Main results:
* `path_gain`: for every law p (no positivity needed) and every normalized density u,
  8 H(u) <= (1 - g) R D(u), with the explicit gain
  g = gain (p 1) w1 w2 = p_1 (w1 w2)^2 / (8 (w1 + w2)^4).
* `path_strict` (target b): for every full-support law, 8/R < alpha(p).
* `path_bounds` (target a, as two-sided bounds): for every full-support law and every h of
  positive variance, 8/((1 - g) R) <= alpha(p) <= 2 E(h) / Var_p(h).
* `symmetric_bounds`: for w = (1, 1) and p = (s, 1 - 2s, s) with 0 < s < 1/2:
  8/((1 - (1-2s)/128) 2) <= alpha(p) <= 2/s.

Not proved: a closed form for alpha(p). A private numerical calculation (not published) reported
values consistent with alpha = 2/s at s = 1/3, 0.45, 0.49, and alpha below twice the spectral gap
for p = (0.1, 0.8, 0.1); that calculation does not establish equality, and none of it is
formalized. The lower bound's gain g is not claimed to be sharp (it is proportional to
p_1). For fixed conductances g tends to 0 as
the middle mass tends to 0, so the lower bound tends to 8/R. If the end masses also tend to 1/2 each, the
upper bound tested at h = (R, 1/w2, 0), whose energy is R and whose variance tends to R^2/4,
tends to 8/R as well.

Proof of the gain, in words. Put f = sqrt u, so the entropy H(u) is the p-average of
phi(f^2) with phi(x) = x log x, and the mass condition is sum p_i f_i^2 = 1. The inequality
D >= 4 E(f) (`sqrt_bound`) reduces the goal 8 H <= (1 - g) R D to 2 H <= (1 - g) R E(f): multiply
by four and use that (1 - g) R >= 0 because g <= 1/2 (`gain_half`). Here
E(f) = w1 (f_0 - f_1)^2 + w2 (f_1 - f_2)^2 is the energy of f. Write X = f_0 - f_1 and
Y = f_1 - f_2. The code has four order branches, which fall into two groups by whether f_1 is
extreme.
* f_1 is the largest or the smallest value. Then every squared difference of f-values is at most
  X^2 + Y^2 (`osc_three`), and the imported oscillation bound `entropy_le_half_osc` gives
  2 H <= X^2 + Y^2. The scalar inequality `osc_core` says X^2 + Y^2 <= (1 - g) R E(f).
* f_1 lies between f_0 and f_2 (two orders, mirror images). Merging the middle atom into the two
  end atoms, in the proportions that keep the mean of f^2, reduces to a two-atom law, where the
  repo's binary entropy inequality `binary_strict` bounds twice its entropy by (a - c)^2. The
  merge can only raise entropy: for l = c^2 < G = a^2 and m = b^2 the chord of x log x between
  the end values lies above its value at the middle value by at least (G - m)(m - l)/(2G)
  (`chord_slack` states this after multiplying by G - l; the reason is convexity of
  x log x - x^2/(2G) on [l, G]). So the merged entropy is at least the true entropy plus
  p_1 (a^2 - b^2)(b^2 - c^2)/(2 a^2); doubling that correction and subtracting it from the
  bound on twice the merged entropy gives `three_point`: 2 H <= (a - c)^2 - p_1 (a^2 - b^2)(b^2 - c^2)/a^2.
  Then `path_core` shows the right side is at most (1 - g) R E(f). Its key identity is the
  series (path) Cauchy-Schwarz: R E(f) = (a - c)^2 + K with K = (w1 X - w2 Y)^2/(w1 w2) >= 0.
  The entropy correction and half of K pay for g (a - c)^2 (`gain_core`), and the other half
  of K covers g K because g <= 1/2.

Route comparison. The upper bound in `path_bounds` calls `lawRate_le` from `FixedLaw.lean`, which
perturbs the constant density u = 1 by a small multiple of h; it is the same perturbation idea
as in [BobkovTetali2006] (Bobkov and Tetali let the perturbation tend to zero, while the Lean
proof uses finite small perturbations). For the lower bound, strictness above 8/R and
the explicit gain g, we did not find a published statement or proof in the sources consulted:
searches on entropy decay or modified log-Sobolev constants for small graphs and effective
resistance, and on three-point birth-death chains; page opened: [BobkovTetali2006] (full
text). So no published proof was compared for the lower bound. The
lower bound combines a convexity estimate for the middle value, the imported two-point entropy
bound, and a squared-remainder identity for the path energy. A failed search does not show absence.

References
* [BobkovTetali2006] S. G. Bobkov and P. Tetali, "Modified Logarithmic Sobolev Inequalities in
  Discrete Settings", J. Theoret. Probab. 19 (2006), doi:10.1007/s10959-006-0016-3
  (author-hosted preprint, full text; its Prop. 3.5 uses the same perturbation idea as the upper
  bound, whose Lean proof goes through `lawRate_le` and `variance_necessary`).

ASCII only.
-/

noncomputable section
namespace Connections.EntropyPath
open Real GK GK.EntropyMixing Discovery.Entropy

/-! ## Scalar part -/

/-- Strong-convexity chord bound for phi(x) = x log x on [l, G], l > 0. For 0 < l <= m <= G and
l < G, the chord of phi from l to G lies at least (G - m)(m - l)/(2G) above phi(m); the displayed
inequality is that statement multiplied by G - l, so it also covers l = G. Reason: phi(x) -
x^2/(2G) is convex on [l, G] (its derivative log x + 1 - x/G is nondecreasing there), and the
quadratic x^2/(2G) contributes exactly the stated gap. -/
theorem chord_slack {l m G : Real} (hl : 0 < l) (hlm : l <= m) (hmG : m <= G) :
    (G - l) * phi m + (G - m) * (m - l) * (G - l) / (2 * G) <=
      (m - l) * phi G + (G - m) * phi l := by
  have hG : 0 < G := lt_of_lt_of_le hl (le_trans hlm hmG)
  have hG0 : Ne G 0 := ne_of_gt hG
  -- Degenerate case l = m = G: all three weights vanish and both sides are 0.
  rcases eq_or_lt_of_le (le_trans hlm hmG) with e | lt
  . have e1 : G - l = 0 := by linarith
    have e2 : m - l = 0 := by linarith
    have e3 : G - m = 0 := by linarith
    rw [e1, e2, e3]
    simp
  . have d : 0 < G - l := sub_pos.mpr lt
    have dne : Ne (G - l) 0 := ne_of_gt d
    -- Derivative of g(t) = t log t - t^2/(2G) is log x + 1 - x/G (product rule for t log t, power
    -- rule for t^2/(2G)); the remaining arithmetic matching of the two forms is routine.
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
    -- g is convex on [l, G] because its derivative is monotone (derivative test for convexity).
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
        -- Need log s + 1 - s/G <= log t + 1 - t/G for s <= t <= G. Use log(t/s) >= 1 - s/t
        -- (the inequality log y >= 1 - 1/y) and (t - s)/G <= (t - s)/t since t <= G.
        have k := Real.one_sub_inv_le_log_of_pos (div_pos t0 s0)
        rw [Real.log_div (ne_of_gt t0) (ne_of_gt s0), inv_div] at k
        have q : (t - s) / G <= 1 - s / t := by
          have e1 : 1 - s / t = (t - s) / t := by field_simp <;> ring
          rw [e1]
          exact div_le_div_of_nonneg_left (sub_nonneg.mpr hst) t0 tG
        have e2 : (t - s) / G = t / G - s / G := sub_div t s G
        linarith
    -- Convexity applied at the weights (m - l)/(G - l) on G and (G - m)/(G - l) on l, whose
    -- weighted point is m; this is the chord inequality for g.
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
    -- Multiply by G - l, then add back the quadratic: e1, e3, e4 are the algebraic identities that
    -- turn the chord gap of x^2/(2G) into (G - m)(m - l)(G - l)/(2G); `linarith` combines them.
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
the middle value. Values a >= b >= c > 0 with masses q0, q1, q2 and unit mean of squares.
The weights q0, q1, q2 are nonnegative and sum to one. The conclusion is
2 H <= (a - c)^2 - q1 (a^2 - b^2)(b^2 - c^2)/a^2 where H is the q-average of phi(x^2).
Why: split the middle atom b between a and c in the proportions that preserve the mean of
squares, apply the two-atom bound to twice the merged entropy, and subtract twice the entropy
that the split gains (`chord_slack` with G = a^2). -/
theorem three_point {q0 q1 q2 a b c : Real} (h0 : 0 <= q0) (h1 : 0 <= q1) (h2 : 0 <= q2)
    (hq : q0 + q1 + q2 = 1) (hc : 0 < c) (hcb : c <= b) (hba : b <= a)
    (mass : q0 * a^2 + q1 * b^2 + q2 * c^2 = 1) :
    2 * (q0 * phi (a^2) + q1 * phi (b^2) + q2 * phi (c^2)) <=
      (a - c)^2 - q1 * ((a^2 - b^2) * (b^2 - c^2) / a^2) := by
  have ha : 0 < a := lt_of_lt_of_le hc (le_trans hcb hba)
  -- Degenerate case c = a: then b = a too, the mass condition gives a^2 = 1, phi(1) = 0, and
  -- both sides vanish.
  rcases eq_or_lt_of_le (le_trans hcb hba) with e | lt
  . have hb : b = a := le_antisymm hba (by rw [<- e]; exact hcb)
    rw [hb, e]
    rw [hb, e] at mass
    have a2 : a^2 = 1 := by linear_combination mass - a^2 * hq
    rw [a2]
    simp [phi]
  -- Main case c < a. Squares keep the order c^2 <= b^2 <= a^2 (nlinarith: x <= y, x > 0
  -- implies x^2 <= y^2).
  . have hl : 0 < c^2 := pow_pos hc 2
    have hlm : c^2 <= b^2 := by nlinarith
    have hmG : b^2 <= a^2 := by nlinarith
    have hlt : c^2 < a^2 := by nlinarith
    have cs := chord_slack hl hlm hmG
    have d : 0 < a^2 - c^2 := sub_pos.mpr hlt
    have dne : Ne (a^2 - c^2) 0 := ne_of_gt d
    have ha2 : Ne (a^2) 0 := ne_of_gt (pow_pos ha 2)
    -- Let lam = (b^2 - c^2)/(a^2 - c^2) in [0, 1], so that b^2 = lam a^2 + (1 - lam) c^2 (rG).
    -- Moving the share lam of q1 to a and 1 - lam to c gives a two-atom law with masses P, Q
    -- (nonnegative, summing to 1) and the same mean of squares (avg).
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
    -- Two-atom bound for the merged law; its mean of squares is 1 and phi 1 = 0, so it reads
    -- 2 (P phi(a^2) + Q phi(c^2)) < (a - c)^2.
    have bin := binary_strict P0 Q0 PQ hc lt
    rw [avg] at bin
    have phi1 : phi 1 = 0 := by simp [phi]
    rw [phi1] at bin
    -- Chord loss at b^2: the chord_slack inequality divided by a^2 - c^2, with lam as the weight.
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
    -- Multiply the per-atom gap by q1. The merged entropy is at least the true entropy plus q1
    -- times the gap; double it, because the binary estimate bounds twice the merged entropy.
    -- Rearranging bounds 2 H by (a - c)^2 minus twice the weighted gap (linarith assembles it).
    have t := mul_le_mul_of_nonneg_left cs' h1
    have e3 : (a^2 - b^2) * (b^2 - c^2) / a^2 = 2 * ((a^2 - b^2) * (b^2 - c^2) / (2 * a^2)) := by
      ring
    rw [e3]
    linarith

/-- The gain: g = q (w1 w2)^2 / (8 (w1 + w2)^4), where q is the probability of the middle vertex
and w1, w2 are the two conductances. It is the fraction of the bound R D / 8 that the middle
mass lets us save. The factor 8 gives the coefficient q/2 on M in `gain_core`; the proof
bounds the coefficient of L^2 separately. -/
def gain (q w1 w2 : Real) : Real := q * (w1 * w2)^2 / (8 * (w1 + w2)^4)

/-- Both w1 w2 and w1 + w2 are symmetric, so the gain is unchanged when the conductances are
exchanged. -/
theorem gain_symm (q w1 w2 : Real) : gain q w2 w1 = gain q w1 w2 := by
  unfold gain
  ring

/-- The gain is positive when the middle mass q and both conductances are positive. -/
theorem gain_pos {q w1 w2 : Real} (hq : 0 < q) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    0 < gain q w1 w2 := by
  unfold gain
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  exact div_pos (mul_pos hq (pow_pos (mul_pos hw1 hw2) 2)) (by positivity)

/-- For q <= 1 and w1, w2 > 0 (the hypothesis `0 <= q` is not used by the proof), the gain
satisfies g (w1 + w2) <= w1: the gain is small enough to be absorbed by one conductance. Reason:
g (w1 + w2) = q (w1 w2)^2 / (8 (w1 + w2)^3), and (w1 w2)^2 <= w1 (w1 + w2)^3 since
w2^2 <= (w1 + w2)^2 and w1 <= w1 + w2. -/
theorem gain_small {q w1 w2 : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) : gain q w1 w2 * (w1 + w2) <= w1 := by
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  -- Cancel one factor of the positive sum w1 + w2 in g (w1 + w2).
  have e : gain q w1 w2 * (w1 + w2) = q * (w1 * w2)^2 / (8 * (w1 + w2)^3) := by
    unfold gain
    field_simp <;> ring
  rw [e]
  -- Clear the denominator: need q (w1 w2)^2 <= w1 * (8 (w1 + w2)^3). Chain: q <= 1, then
  -- (w1 w2)^2 = w1 * (w1 w2^2) <= w1 (w1 + w2)^3; the factor 8 only enlarges the right side,
  -- since w1 (w1 + w2)^3 > 0.
  refine ep_div_le (by positivity) ?_
  have h1 : w1 * w2^2 <= (w1 + w2) * (w1 + w2)^2 :=
    mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (le_of_lt s0)
  have h2 : (w1 * w2)^2 = w1 * (w1 * w2^2) := by ring
  have h3 : q * (w1 * w2)^2 <= (w1 * w2)^2 := mul_le_of_le_one_left (sq_nonneg _) hq1
  have h4 := mul_le_mul_of_nonneg_left h1 (le_of_lt hw1)
  have h5 : 0 < w1 * (w1 + w2)^3 := mul_pos hw1 (pow_pos s0 3)
  nlinarith

/-- For 0 <= q <= 1 and positive conductances the gain is at most 1/2: add `gain_small` to its copy
with w1 and w2 exchanged to get 2 g (w1 + w2) <= w1 + w2. -/
theorem gain_half {q w1 w2 : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) : gain q w1 w2 <= 1/2 := by
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  -- Two copies of gain_small, for w1 and for w2, give (2 g - 1)(w1 + w2) <= 0; as w1 + w2 > 0
  -- this forces 2 g <= 1.
  have a1 := gain_small hq0 hq1 hw1 hw2
  have a2 := gain_small hq0 hq1 hw2 hw1
  rw [gain_symm] at a2
  nlinarith

/-- Case f_1 extreme: for w1, w2 > 0, 0 <= q <= 1 and any real X, Y (the two edge differences),
X^2 + Y^2 <= (1 - g) R (w1 X^2 + w2 Y^2) where R = 1/w1 + 1/w2. Expanding
R (w1 X^2 + w2 Y^2) gives X^2 + Y^2 plus
cross terms X^2 w1/w2 + Y^2 w2/w1, which are large enough to absorb the factor 1 - g
because `gain_small` gives g (w1 + w2) <= w1 and <= w2. -/
theorem osc_core {q w1 w2 X Y : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) :
    X^2 + Y^2 <= (1 - gain q w1 w2) * (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) := by
  have a1 := gain_small hq0 hq1 hw1 hw2
  have a2 := gain_small hq0 hq1 hw2 hw1
  rw [gain_symm] at a2
  have w10 : Ne w1 0 := ne_of_gt hw1
  have w20 : Ne w2 0 := ne_of_gt hw2
  -- Identity: right side minus left side = X^2 (w1 - g (w1 + w2))/w2 + Y^2 (w2 - g (w1 + w2))/w1;
  -- both terms are nonnegative by gain_small, so linarith finishes.
  have e : (1 - gain q w1 w2) * (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) - (X^2 + Y^2) =
      X^2 * (w1 - gain q w1 w2 * (w1 + w2)) / w2 + Y^2 * (w2 - gain q w1 w2 * (w2 + w1)) / w1 := by
    field_simp <;> ring
  have t1 : 0 <= X^2 * (w1 - gain q w1 w2 * (w1 + w2)) / w2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (le_of_lt hw2)
  have t2 : 0 <= Y^2 * (w2 - gain q w1 w2 * (w2 + w1)) / w1 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (le_of_lt hw1)
  linarith

/-- The gain absorbs a loss controlled by L and M. Assume w1, w2 > 0, 0 <= q <= 1, M >= 0 and
(w1 w2 X)^2 <= (w1 + w2)^2 (2 L^2 + 4 (w1 + w2)^2 M), then g X^2 <= q M + L^2/(2 w1 w2).
Here X will be a - c, L the path imbalance w1 (a - b) - w2 (b - c) and M a lower bound for the
correction per unit middle mass in the estimate for 2 H. Proof: multiply the hypothesis by q and
divide by 8 (w1 + w2)^4 to get g X^2 <= q M/2 + q L^2/(4 (w1 + w2)^2), then use
4 (w1 + w2)^2 >= 2 q w1 w2 (since (w1 + w2)^2 >= 4 w1 w2 and q <= 1). -/
theorem gain_core {q w1 w2 X M L : Real} (hq0 : 0 <= q) (hq1 : q <= 1) (hw1 : 0 < w1)
    (hw2 : 0 < w2) (hM : 0 <= M)
    (hX : (w1 * w2 * X)^2 <= (w1 + w2)^2 * (2 * L^2 + 4 * (w1 + w2)^2 * M)) :
    gain q w1 w2 * X^2 <= q * M + L^2 / (2 * (w1 * w2)) := by
  have s0 : 0 < w1 + w2 := add_pos hw1 hw2
  have k0 : 0 < w1 * w2 := mul_pos hw1 hw2
  have sne : Ne (w1 + w2) 0 := ne_of_gt s0
  have kne : Ne (w1 * w2) 0 := ne_of_gt k0
  have four : 4 * (w1 * w2) <= (w1 + w2)^2 := by nlinarith [sq_nonneg (w1 - w2)]
  -- Rewrite g X^2 using the definition, then insert the hypothesis hX (scaled by q >= 0).
  have e1 : gain q w1 w2 * X^2 = q * (w1 * w2 * X)^2 / (8 * (w1 + w2)^4) := by
    unfold gain
    ring
  have step : q * (w1 * w2 * X)^2 / (8 * (w1 + w2)^4) <=
      q * ((w1 + w2)^2 * (2 * L^2 + 4 * (w1 + w2)^2 * M)) / (8 * (w1 + w2)^4) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hq0) (by positivity)
  have e3 : q * ((w1 + w2)^2 * (2 * L^2 + 4 * (w1 + w2)^2 * M)) / (8 * (w1 + w2)^4) =
      q * M / 2 + q * L^2 / (4 * (w1 + w2)^2) := by
    field_simp <;> ring
  -- Compare the two L^2 terms: q L^2/(4 (w1+w2)^2) <= L^2/(2 w1 w2) because
  -- q * 2 w1 w2 <= 4 (w1 + w2)^2 (qk); then, since q M >= 0, enlarge q M / 2 to q M.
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

/-- Case f_1 between f_0 and f_2 (a >= b >= c > 0, b at the middle vertex, w1 on the edge
joining a to b and w2 on the edge joining b to c), for w1, w2 > 0 and 0 <= q <= 1:
(a - c)^2 - q (a^2 - b^2)(b^2 - c^2)/a^2 <= (1 - g) R (w1 (a - b)^2 + w2 (b - c)^2) with
R = 1/w1 + 1/w2 and g the gain. It bounds the `three_point` right side by (1 - g) R times the
energy. The loss in R E >= (a - c)^2 is the nonnegative path term (w1 (a - b) - w2 (b - c))^2/(w1 w2);
the gain is paid for from the entropy loss q (...) and from half of that path term. -/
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
  -- Notation: X = a - b, Y = b - c, L = w1 X - w2 Y (the imbalance), M = X Y b / a.
  -- hT: M is at most T = (a^2 - b^2)(b^2 - c^2)/a^2, the correction per unit middle mass in
  -- the bound on 2 H: their difference T - M is X Y (a c + b^2 + b c)/a^2 >= 0 (all factors
  -- nonnegative), by the identity `key`.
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
  -- hX is the hypothesis `gain_core` needs: (w1 w2 (a - c))^2 <= (w1+w2)^2 (2 L^2 + 4 (w1+w2)^2 M).
  -- Two cases by whether b is at least a/2.
  have hX : (w1 * w2 * (a - c))^2 <= (w1 + w2)^2 *
      (2 * (w1 * (a - b) - w2 * (b - c))^2 + 4 * (w1 + w2)^2 * ((a - b) * (b - c) * b / a)) := by
    rcases le_total a (2 * b) with h | h
    -- Case a <= 2b: then X Y <= 2 M (since b/a >= 1/2). Also w1 w2 (a - c) <= (w1+w2)(w1 X + w2 Y)
    -- because the difference is w1^2 X + w2^2 Y >= 0. Square it, expand
    -- (w1 X + w2 Y)^2 = L^2 + 4 w1 w2 X Y, and bound 4 w1 w2 <= (w1+w2)^2 (`four`). With
    -- s = w1 + w2 this gives L^2 + 4 w1 w2 X Y <= L^2 + 2 s^2 M
    -- (as X Y <= 2 M), which is at most 2 L^2 + 4 s^2 M.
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
    -- Case a >= 2b: then 2X >= a and 0 <= Y <= b, so a Y <= a b <= 2 X b, giving Y^2 <= 2 M.
    -- Put s = w1 + w2. Then s (L + s Y) - w1 w2 (a - c) = w1^2 (a - c) >= 0. Square this
    -- inequality between nonnegative quantities and use (L + sY)^2 <= 2 L^2 + 2 s^2 Y^2
    -- (nlinarith, from (L - sY)^2 >= 0).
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
  -- Assemble with K = L^2/(w1 w2): gain_core gives g (a - c)^2 <= q M + K/2 <= q T + K/2 (hT).
  -- Also g K <= K/2 since g <= 1/2, and the path identity RE says R E = (a - c)^2 + K. Adding,
  -- g R E <= q T + K, which rearranges to the goal (linarith).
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

/-- If w1 > 0 and w2 > 0, every weight assigned by `pathW` is nonnegative (check both edges). -/
theorem pathW_nonneg {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    forall e, 0 <= pathW w1 w2 e := by
  intro e
  fin_cases e <;> simp [pathW, le_of_lt hw1, le_of_lt hw2]

/-- The energy of a potential h on the path is w1 (h_0 - h_1)^2 + w2 (h_1 - h_2)^2: the sum over
the two edges, written out. -/
theorem path_energy (w1 w2 : Real) (h : Fin 3 -> Real) :
    energy pathA pathB (pathW w1 w2) h = w1 * (h 0 - h 1)^2 + w2 * (h 1 - h 2)^2 := by
  unfold energy
  rw [Fin.sum_univ_two]
  rfl

/-- Every value of a function on three points is one of its three listed values (case split on
the index). -/
theorem fin3 (f : Fin 3 -> Real) (k : Fin 3) : f k = f 0 \/ f k = f 1 \/ f k = f 2 := by
  fin_cases k <;> simp

/-- When f_1 is the largest or the smallest value, every squared difference is at most
the sum of the two edge squares. Hypothesis: (f_0 - f_1)(f_2 - f_1) >= 0, which says exactly that
f_1 is not strictly between f_0 and f_2. Then for the pair of endpoints 0, 2 (in either order),
(f_0 - f_2)^2 = X^2 + Y^2 + 2 X Y, where X = f_0 - f_1 and Y = f_1 - f_2; the hypothesis says
-X Y >= 0, so the cross term is nonpositive. -/
theorem osc_three (f : Fin 3 -> Real) (hint : 0 <= (f 0 - f 1) * (f 2 - f 1)) (i j : Fin 3) :
    (f i - f j)^2 <= (f 0 - f 1)^2 + (f 1 - f 2)^2 := by
  -- Check all nine pairs (i, j); linarith uses the hypothesis for the endpoint pairs and the
  -- two squares being nonnegative for the pairs that involve vertex 1 or repeat an index.
  have s1 := sq_nonneg (f 0 - f 1)
  have s2 := sq_nonneg (f 1 - f 2)
  rcases fin3 f i with hi | hi | hi <;> rcases fin3 f j with hj | hj | hj <;>
    rw [hi, hj] <;> linarith

/-- The path with positive conductances is connected: 0, 1, 2 are linked through positive edges
(each edge is usable in both directions, and 0 reaches 2 through 1). -/
theorem path_connected {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    Connected pathA pathB (pathW w1 w2) := by
  -- The four one-step moves, then every pair of vertices is reached by a chain of at most two.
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

/-- Pair bounds on the path, for w1, w2 > 0: each of X^2, Y^2, (X+Y)^2 is at most
R (w1 X^2 + w2 Y^2), with R = 1/w1 + 1/w2.
Here X, Y are the two edge differences of a potential, so the three squares are the squared
differences across edge 0, edge 1 and the whole path. The last one is the series-resistance
bound: R E - (X + Y)^2 = (w1 X - w2 Y)^2/(w1 w2) >= 0. -/
theorem path_pairs {w1 w2 X Y : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    X^2 <= (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) /\
    Y^2 <= (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) /\
    (X + Y)^2 <= (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) := by
  have w10 : Ne w1 0 := ne_of_gt hw1
  have w20 : Ne w2 0 := ne_of_gt hw2
  -- With q = 0 the gain vanishes and `osc_core` reads X^2 + Y^2 <= R E.
  have o := osc_core (q := 0) (X := X) (Y := Y) (le_refl 0) zero_le_one hw1 hw2
  have g0 : gain 0 w1 w2 = 0 := by simp [gain]
  rw [g0, sub_zero, one_mul] at o
  have e : (1/w1 + 1/w2) * (w1 * X^2 + w2 * Y^2) - (X + Y)^2 =
      (w1 * X - w2 * Y)^2 / (w1 * w2) := by
    field_simp <;> ring
  have t : 0 <= (w1 * X - w2 * Y)^2 / (w1 * w2) :=
    div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hw1 hw2))
  -- X^2 <= X^2 + Y^2 <= R E and likewise for Y (each uses the other square being >= 0); the
  -- third claim is the identity e with the nonnegative remainder t.
  refine And.intro ?_ (And.intro ?_ ?_)
  . nlinarith [sq_nonneg Y]
  . nlinarith [sq_nonneg X]
  . linarith

/-- For w1, w2 > 0 the resistance diameter of the path is the series resistance 1/w1 + 1/w2: the
largest ratio (h_i - h_j)^2 / E(h) over vertex pairs and potentials h of positive energy. -/
theorem path_diameter {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) :
    diameter pathA pathB (pathW w1 w2) = 1/w1 + 1/w2 := by
  -- Plan: the diameter is the least r such that (h_i - h_j)^2 <= r E(h) for all h, i, j
  -- (`diameter_spec`). Upper bound: R has this property. Lower bound: one test potential.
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
  -- Lower bound: the potential h = (R, 1/w2, 0) has energy w1 (1/w1)^2 + w2 (1/w2)^2 = R and
  -- end-to-end difference R, so R^2 <= diameter * R, i.e. R <= diameter.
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
8 H(u) <= (1 - g) R D(u) with g = gain (p 1) w1 w2. Hypotheses: w1, w2 > 0 and `Normalized`
(p nonnegative, summing to 1, and u of p-mean 1); no positivity of p is needed. It improves the
imported bound 8 H <= R D by the factor 1 - g, and is the engine for strictness. -/
theorem path_gain {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) {p : Fin 3 -> Real}
    {u : Fin 3 -> Pos} (h : Normalized Finset.univ p u) :
    8 * entropy Finset.univ p u <=
      (1 - gain (p 1) w1 w2) * (1/w1 + 1/w2) * prod pathA pathB (pathW w1 w2) u := by
  -- Step 1: with f = sqrt u, the dissipation D(u) is at least 4 E(f) (`sqrt_bound`). The next
  -- lines only name f, record f_i > 0, f_i^2 = u_i, p_i >= 0, sum p_i = 1, sum p_i f_i^2 = 1,
  -- and rewrite the entropy as sum p_i phi(f_i^2) over the three vertices.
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
  -- Step 2 (key): 2 H <= (1 - g) R E(f), by cases on the order of f_0, f_1, f_2.
  have key : 2 * entropy Finset.univ p u <=
      (1 - gain (p 1) w1 w2) * (1/w1 + 1/w2) * (w1 * (f 0 - f 1)^2 + w2 * (f 1 - f 2)^2) := by
    rcases le_total (f 1) (f 0) with a10 | a01 <;> rcases le_total (f 2) (f 1) with a21 | a12
    -- f_0 >= f_1 >= f_2 (decreasing): `three_point` with a, b, c = f_0, f_1, f_2 and masses
    -- p_0, p_1, p_2, then `path_core` converts its right side into (1 - g) R E(f).
    . have t1 := three_point p0 p1 p2 hs (fpos 2) a21 a10 hm
      have t2 := path_core p1 q1 hw1 hw2 (fpos 2) a21 a10
      rw [hH]
      linarith
    -- f_1 is the smallest value (f_1 <= f_0 and f_1 <= f_2): every squared difference of
    -- f-values is at most X^2 + Y^2 (`osc_three`), so `entropy_le_half_osc` gives
    -- 2 H <= X^2 + Y^2, and `osc_core` bounds X^2 + Y^2 by (1 - g) R E(f).
    . have o := osc_core (X := f 0 - f 1) (Y := f 1 - f 2) p1 q1 hw1 hw2
      have hint := mul_nonneg (sub_nonneg.mpr a10) (sub_nonneg.mpr a12)
      have e := entropy_le_half_osc (A := (f 0 - f 1)^2 + (f 1 - f 2)^2) h
        (fun i _ j _ => by rw [fi, fi]; exact osc_three f hint i j)
      linarith
    -- f_1 is the largest value: same argument, with the product hypothesis of `osc_three`
    -- obtained from the two sign conditions.
    . have o := osc_core (X := f 0 - f 1) (Y := f 1 - f 2) p1 q1 hw1 hw2
      have hint0 := mul_nonneg (sub_nonneg.mpr a01) (sub_nonneg.mpr a21)
      have hint : 0 <= (f 0 - f 1) * (f 2 - f 1) := by linarith
      have e := entropy_le_half_osc (A := (f 0 - f 1)^2 + (f 1 - f 2)^2) h
        (fun i _ j _ => by rw [fi, fi]; exact osc_three f hint i j)
      linarith
    -- f_0 <= f_1 <= f_2 (increasing): mirror image of the first case. The roles of the two
    -- edges swap (conductances w2, w1 in `path_core`, hence `gain_symm`), and the masses are
    -- listed from the vertex with the largest value: p_2, p_1, p_0.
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
  -- Step 3: multiply sb (4 E(f) <= D) by the nonnegative factor (1 - g) R (nonnegative as g <= 1/2)
  -- and combine with key: 8 H <= 4 (1 - g) R E(f) <= (1 - g) R D.
  have c0 : 0 <= (1 - gain (p 1) w1 w2) * (1/w1 + 1/w2) :=
    mul_nonneg (by linarith [gain_half p1 q1 hw1 hw2]) (by positivity)
  have m := mul_le_mul_of_nonneg_left sb c0
  nlinarith

/-- Two-sided bounds at a fixed full-support law (target a). For w1, w2 > 0, p positive at every
vertex and summing to 1, and any h with positive variance under p:
8/((1 - g) R) <= alpha(p) <= 2 E(h)/Var_p(h). The lower bound is `lawRate_ge` fed with
`path_gain`; the upper bound is the linearization `lawRate_le`. -/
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
  -- C = (1 - g) R is positive because g <= 1/2 (`gain_half`), so `lawRate_ge` applies.
  have g1 := gain_half (le_of_lt (hp 1)) q1 hw1 hw2
  have C0 : 0 < (1 - gain (p 1) w1 w2) * (1/w1 + 1/w2) :=
    mul_pos (by linarith) (by positivity)
  -- Perturb the constant density 1 by a small multiple of h minus its p-mean: this gives a
  -- normalized density of positive entropy, hence a quotient in the rate set.
  have ne := lawRates_nonempty (a := pathA) (b := pathB) (pathW_nonneg hw1 hw2)
    (fun k => le_of_lt (hp k)) hs hv
  refine And.intro ?_ ?_
  . exact lawRate_ge C0 ne (fun u m => path_gain hw1 hw2 m)
  . have t := lawRate_le (a := pathA) (b := pathB) (pathW_nonneg hw1 hw2)
      (fun k => le_of_lt (hp k)) hs h hv
    rw [path_energy] at t
    exact t

/-- Target (b): at every full-support law the best rate is strictly above 8/R. Hypotheses:
w1, w2 > 0, p positive at all three vertices, summing to 1; R is the resistance diameter. Since
the middle mass p_1 is positive the gain is positive, so 8/R < 8/((1 - g) R) <= alpha(p). -/
theorem path_strict {w1 w2 : Real} (hw1 : 0 < w1) (hw2 : 0 < w2) {p : Fin 3 -> Real}
    (hp : forall k, 0 < p k) (hs : Finset.univ.sum p = 1) :
    8 / diameter pathA pathB (pathW w1 w2) < lawRate pathA pathB (pathW w1 w2) p := by
  -- Any nonconstant h will do: h = (0, 0, 1) has positive variance since every vertex has mass.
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
  -- 8/R < 8/C holds when 0 < C < R; here C = (1 - g) R < R exactly because g > 0 and R > 0
  -- (nlinarith checks (1 - g) R < R from g R > 0).
  refine div_lt_div_of_pos_left (by norm_num) (mul_pos (by linarith) R0) ?_
  nlinarith

/-- Instance: unit conductances and the symmetric law (s, 1 - 2s, s), 0 < s < 1/2.
Lower bound from `path_gain` (gain (1-2s)/128), upper bound 2/s from h = (1, 0, -1)
(the prior-art numerics report alpha = 2/s at s = 1/3, 0.45, 0.49; not proved here).
Here R = 2, and h = (1, 0, -1) has mean 0, variance 2 s and energy 2, so 2 E/Var = 2/s. -/
theorem symmetric_bounds {s : Real} (h0 : 0 < s) (h1 : s < 1/2) :
    8 / ((1 - (1 - 2*s)/128) * 2) <= lawRate pathA pathB (pathW 1 1) ![s, 1 - 2*s, s] /\
    lawRate pathA pathB (pathW 1 1) ![s, 1 - 2*s, s] <= 2 / s := by
  -- Evaluate the explicit vectors, check the law is positive and sums to 1, compute the variance
  -- of h = (1, 0, -1) under it (2 s), then specialize `path_bounds` to w = (1, 1).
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
