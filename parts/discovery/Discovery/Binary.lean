import GKResearchLab.EntropyMixing
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-! A strict binary entropy bound via one derivative in the upper endpoint.
The weights are fixed. All logarithms are natural.

What is proved. Write phi(x) = x log x. For weights p, q >= 0 with p + q = 1 and
0 < a < b, `binary_strict` states
  2 (p phi(b^2) + q phi(a^2) - phi(p b^2 + q a^2)) < (b - a)^2.
Read it on a two-point space with law (p, q) and a function f taking the values b and a.
The bracket is the entropy Ent(f^2) = E phi(f^2) - phi(E f^2) (Jensen gap of the convex
function phi). For a function taking the two values 0 < a < b, the theorem gives
Ent(f^2) < (b - a)^2 / 2 for every choice of weights, including p = 0 and p = 1. The constant
1/2 does not depend on p, which is what the later files need.

Idea of the argument. Keep p, q, a fixed and let the upper endpoint t >= a move. Put
F(t) = (t - a)^2 - 2 (p phi(t^2) + q phi(a^2) - phi(p t^2 + q a^2)). Then F(a) = 0 and, by the
chain rule, F'(t) = 2 ((t - a) - 2 p t (log t^2 - log(p t^2 + q a^2))). The private lemma
`step` (for p, q > 0) shows F'(t) > 0 for t > a, so F is strictly increasing and F(b) > F(a) = 0.
If either weight is zero the entropy bracket vanishes and the claim is immediate. `step`
rests on two elementary facts: `log_step` (log x < (x - 1/x)/2 for x > 1, which is
y < sinh y for y > 0 at y = log x) and `moment_bound` (2 p q (t + a) <= sqrt(p t^2 + q a^2)).

Comparison with the literature. For each Bernoulli law with 0 < p < 1 and q = 1 - p,
the sharp coefficient is p q (log q - log p)/(q - p), and at p = q it is defined by its
limit, 1/2. The Lean theorem gives a strict bound with the uniform coefficient 1/2. For the
Bernoulli law [ChafaiMalrieu2010] state in Lemma 4.1 (Section 4) that
Ent(f^2) <= ((log q - log p)/(q - p)) p q (f(0) - f(1))^2 and that this function of p cannot
be improved; they attribute it to Diaconis and Saloff-Coste and to Higuchi and Yoshida, and
point to an elementary proof by Bobkov in Saloff-Coste's Saint-Flour notes, which we did not
read. [BobkovTetali2006] give the sharp log-Sobolev constant for Bernoulli measures (the biased
cube, of which the two-point space is the one-factor case) as Example 3.8, (3.11), crediting
Diaconis and Saloff-Coste. For unequal positive weights, p q (log q - log p)/(q - p) is at
most sqrt(p q) <= 1/2 (by log x <= (x - 1/x)/2 at x = sqrt(max/min)); at equal weights it
equals 1/2. This turns the published inequality into the non-strict form of ours; the
comparison is our remark and is not formalized here. Route: no published proof was read, so we make no
claim about whether the route (differentiate in the upper endpoint at fixed weights) matches
one. What the Lean file adds to the quoted statement is the strict inequality, valid for
every weight in [0, 1], with no limit or case split on p other than the endpoints p = 0, 1.

References
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev Inequalities in
  Discrete Settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3.
[ChafaiMalrieu2010] D. Chafai, F. Malrieu, "On fine properties of mixtures with respect to
  concentration of measure and Sobolev type inequalities", Ann. Inst. Henri Poincare
  Probab. Stat. 46 (2010) 72-96, arXiv:0805.0987. -/
noncomputable section
namespace Discovery.Entropy
open Real Set

/-- The entropy integrand phi(x) = x log x on the reals, convex for x > 0. -/
def phi (x : ℝ) : ℝ := x * log x

/-- Chain rule for phi after a function f: if f has derivative y at x and f x > 0, then
phi(f z) has derivative (log (f x) + 1) y at x. It rests on d/dx (x log x) = log x + 1. -/
theorem dphi {f : ℝ → ℝ} {x y : ℝ} (h : HasDerivAt f y x) (hp : 0 < f x) :
    HasDerivAt (fun z => phi (f z)) ((log (f x) + 1)*y) x :=
  (Real.hasDerivAt_mul_log hp.ne').comp x h

/-- An upper bound on a logarithmic increment from the strict sinh inequality. For t > 0 and
0 < m < t^2, with r = sqrt m < t, the claim reads 2 r t log(t/r) < t^2 - r^2. Equivalently
log x < (x - 1/x)/2 for x = t/r > 1, the strict inequality y < sinh y at y = log x > 0. -/
theorem log_step {t m : ℝ} (ht : 0 < t) (hm : 0 < m) (h : m < t^2) :
    √m * t * (log (t^2) - log m) < t^2 - m := by
  have hr := sqrt_pos.mpr hm
  -- r < t, because m < t^2 and the square root is increasing.
  have hs : √m < t := (sqrt_lt_sqrt hm.le h).trans_eq (sqrt_sq ht.le)
  -- y < sinh y holds for every y > 0; apply it at y = log(t/r), positive since t/r > 1.
  have g := Real.self_lt_sinh_iff.mpr (Real.log_pos ((one_lt_div hr).mpr hs))
  -- Write sinh y = (e^y - e^(-y))/2 with e^y = t/r, so e^(-y) = r/t, and split
  -- log(t/r) = log t - log r = log t - (log m)/2.
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_log (div_pos ht hr),inv_div,
    Real.log_div ht.ne' hr.ne',Real.log_sqrt hm.le] at g
  -- Multiply by r t > 0 (order is kept).
  have d := mul_lt_mul_of_pos_left g (mul_pos hr ht)
  -- r t (t/r - r/t)/2 = (t^2 - r^2)/2 = (t^2 - m)/2 (clear denominators; r^2 = m).
  rw [show √m * t * ((t/√m - √m/t)/2) = (t^2-m)/2 by
    have hh := sq_sqrt hm.le
    field_simp
    nlinarith] at d
  -- log(t^2) = 2 log t, so the goal is exactly twice the inequality just obtained.
  rw [Real.log_pow]
  norm_num
  linarith

/-- Two elementary weighted squares supply the sharp derivative constant. For p, q > 0 with
p + q = 1: 2 p q (t + a) <= sqrt(p t^2 + q a^2). Squaring, it follows from 4 p q <= 1 and
p q (t + a)^2 <= p t^2 + q a^2. Since p + q = 1, the gap p t^2 + q a^2 - p q (t + a)^2 equals
(p t - q a)^2, a two-term Cauchy-Schwarz inequality. Together with 4 p q <= 1 this bounds the
square of the left side by the radicand; taking square roots bounds its absolute value, hence
the left side itself (even if t + a < 0). -/
private theorem moment_bound {p q t a : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) :
    2*p*q*(t+a) ≤ √(p*t^2 + q*a^2) := by
  -- 4 p q <= 1, since 1 - 4 p q = (p + q)^2 - 4 p q = (p - q)^2 >= 0.
  have h1 : 4*p*q ≤ 1 := by nlinarith [sq_nonneg (p-q),congrArg (fun r : ℝ => r^2) hs]
  -- It suffices to show the square of the left side is at most the radicand.
  have h2 : (2*p*q*(t+a))^2 ≤ p*t^2 + q*a^2 := by
    calc
      -- (2 p q (t+a))^2 = (4 p q) (p q (t+a)^2).
      _ = (4*p*q)*(p*q*(t+a)^2) := by ring
      -- Use 4 p q <= 1 on the nonnegative factor p q (t+a)^2.
      _ ≤ 1*(p*q*(t+a)^2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      -- p q (t+a)^2 <= (p+q)(p t^2 + q a^2): the gap is (p t - q a)^2 >= 0, and p + q = 1.
      _ ≤ p*t^2 + q*a^2 := by
        have a1 := congrArg (fun x : ℝ => x * (p*t^2+q*a^2)) hs
        dsimp only at a1
        nlinarith only [sq_nonneg (p*t-q*a),a1]
  -- x <= |x| <= sqrt y whenever x^2 <= y.
  exact (le_abs_self _).trans (abs_le_sqrt h2)

/-- The derivative estimate behind `binary_strict`. For p, q > 0 with p + q = 1 and 0 < a < t:
2 p t (log t^2 - log(p t^2 + q a^2)) < t - a. With m = p t^2 + q a^2 it combines
`log_step` for the pair (t, m) with `moment_bound`. -/
private theorem step {p q t a : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (ha : 0 < a) (hat : a < t) :
    2*p*t*(log (t^2) - log (p*t^2 + q*a^2)) < t-a := by
  have ht := ha.trans hat
  -- t^2 - m = q (t+a)(t-a), by substituting p = 1 - q.
  have eq : t^2 - (p*t^2+q*a^2) = q*(t+a)*(t-a) := by
    have m : p = 1-q := by linarith
    rw [m]
    ring
  -- Hence m < t^2, as q (t+a)(t-a) > 0.
  have lt : p*t^2+q*a^2 < t^2 := sub_pos.mp (eq.symm ▸
    (show 0 < q*(t+a)*(t-a) by have : 0 < t-a := sub_pos.mpr hat; positivity))
  have hm : 0 < p*t^2+q*a^2 := by positivity
  -- `log_step` for (t, m): sqrt m * t * (log t^2 - log m) < t^2 - m.
  have d := log_step ht hm lt
  -- Multiply by 2 p > 0.
  have z := mul_lt_mul_of_pos_left d (show 0 < 2*p by positivity)
  -- `moment_bound` times t - a >= 0: 2 p q (t+a)(t-a) <= sqrt m (t-a).
  have v := mul_le_mul_of_nonneg_right (moment_bound (t := t) (a := a) hp hq hs)
    (sub_nonneg.mpr hat.le)
  -- Let L = 2 p t (log t^2 - log m). After substituting t^2 - m = q (t+a)(t-a), z reads
  -- sqrt m * L < 2 p q (t+a)(t-a), and by v the right side is at most sqrt m * (t-a).
  -- Cancel the positive factor sqrt m.
  apply lt_of_mul_lt_mul_left _ (sqrt_nonneg (p*t^2+q*a^2))
  rw [eq] at z
  linarith only [z,v]

/-- The strict binary entropy bound: for p, q >= 0 with p + q = 1 and 0 < a < b,
2 (p phi(b^2) + q phi(a^2) - phi(p b^2 + q a^2)) < (b - a)^2, where phi(x) = x log x.
The bracket is Ent(f^2) for f taking the value b with probability p and a with probability q.
Proof: the function F(t) = (t-a)^2 - 2(...) vanishes at t = a and has positive derivative
for t > a (`step`), so F(b) > 0. The weights p = 0 and q = 0 are handled directly: the
entropy bracket vanishes. -/
theorem binary_strict {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1)
    (ha : 0 < a) (hab : a < b) :
    2*(p*phi (b^2) + q*phi (a^2) - phi (p*b^2+q*a^2)) < (b-a)^2 := by
  have gap := sq_pos_of_pos (sub_pos.mpr hab)
  -- Case p = 0 (so q = 1): the bracket is phi(a^2) - phi(a^2) = 0, below (b-a)^2.
  rcases hp.eq_or_lt with u|hp
  · rw [← u] at hs ⊢
    simp only [zero_add] at hs
    simpa [hs] using gap
  -- Case q = 0 (so p = 1): the bracket is phi(b^2) - phi(b^2) = 0, below (b-a)^2.
  rcases hq.eq_or_lt with u|hq
  · rw [← u] at hs ⊢
    simp only [add_zero] at hs
    simpa [hs] using gap
  -- Both weights are now positive. F(t) is the gap between the two sides, as a function of
  -- the upper endpoint t.
  let F (t : ℝ) := (t-a)^2 - 2*(p*phi (t^2) + q*phi (a^2) - phi (p*t^2+q*a^2))
  have hd (t : ℝ) (ht : a ≤ t) : HasDerivAt F
      (2*((t-a) - 2*p*t*(log (t^2)-log (p*t^2+q*a^2)))) t := by
    have tp := ha.trans_le ht
    -- Chain rule: d/dt t^2 = 2t, then `dphi` for phi(t^2) and for phi(p t^2 + q a^2)
    -- (positivity supplies t^2 > 0 and p t^2 + q a^2 > 0, using t >= a > 0).
    have g := (hasDerivAt_id' t).fun_pow 2
    have l := dphi g (by positivity)
    have r := dphi ((g.const_mul p).add_const (q*a^2)) (by positivity)
    -- Assemble the derivative of F; `ring` checks that the result is
    -- 2 ((t-a) - 2 p t (log t^2 - log(p t^2 + q a^2))).
    apply (((((hasDerivAt_id' t).sub_const a).fun_pow 2).sub
      ((((l.const_mul p).add_const (q*phi (a^2))).sub r).const_mul 2))).congr_deriv
    dsimp
    ring
  -- F is strictly increasing on [a, infinity): continuous there, with positive derivative
  -- on the interior, by `step`.
  have mono : StrictMonoOn F (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    rw [(hd x hx.le).deriv]
    exact mul_pos (by norm_num) (sub_pos.mpr (step hp hq hs ha hx))
  -- F(a) = 0, because p + q = 1 turns each bracket into zero.
  have z : F a = 0 := by
    dsimp [F]
    rw [← add_mul,hs,one_mul,← add_mul,hs]
    ring
  -- Strict monotonicity from a to b gives F(b) > F(a) = 0, which is the claim.
  have g := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hab.le) hab
  rw [z] at g
  exact sub_pos.mp g
end Discovery.Entropy
