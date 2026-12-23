import GKResearchBridges

/-!
# What is lost when parallel positive fluxes are pooled?

A and B are total forward and reverse flows. The positive profiles p and q
are normalized separately. Only static, finite observations are used.

For example, two channels can carry opposite flows of sizes 3 and 1, with
the order reversed in the other channel. Both totals are 4. The pooled
loss is zero even though each channel contributes a positive loss.

Apply the log sum inequality in [CoverThomas1991], Theorem 2.7.1, once in
each direction to see why pooling cannot increase the loss. The equality
condition there is a constant flow ratio. With the totals removed, this
says the two profiles agree on the observed indices. Here `identity` keeps
the exact remainder in both directions. The proof of `exact_iff` uses a
lower bound by squared distances between square roots.

The unweighted step of `lower` is Proposition 3.3 in [Taneja2005], in the
normalization of equation (1.1). That proof compares second derivatives.
Here we apply `sqrt_dissipation` to each pair before summing. See also
`GKResearchBridges` for the scalar inequality and the message bound.

The separate message calculation asks how much error reaches a parent
when children have different tolerances. Definition 6 in [RestrepoEtAl2011]
weights partial derivatives by child type. We bound finite changes in log
coordinates for one update. No convergence of a tree process is claimed.

References
[CoverThomas1991] T. M. Cover and J. A. Thomas, Elements of Information
Theory, Wiley, 1991, chapter 2, ISBN:0-471-06259-6.
[Taneja2005] I. J. Taneja, Inequalities Among Symmetric Divergence
Measures and Their Refinement, arXiv:math/0501303, 2005.
[RestrepoEtAl2011] R. Restrepo, J. Shin, P. Tetali, E. Vigoda and
L. Yang, Improved Mixing Condition on the Grid for Counting and Sampling
Independent Sets, arXiv:1105.0914, 2011.
-/
noncomputable section
namespace Observations.Flux
open Finset GK Research Real
variable {ι : Type*} (s : Finset ι) (p q : ι → GK.Pos)

/-- The mean log ratio under p for normalized profiles on s. This is the
Kullback-Leibler divergence with natural logarithms. -/
def kl := ∑ i ∈ s, (p i).val * (log (p i).val - log (q i).val)

/-- The flow difference times the log ratio for positive flows. Swapping
directions reverses both signs, so this quantity is symmetric. -/
def loss (x y : ℝ) := (x-y)*(log x-log y)

/-- Add the channel losses before discarding the channel labels.
Each direction allocates its own total according to its profile. -/
def resolved (A B : ℝ) := ∑ i ∈ s, loss (A*(p i).val) (B*(q i).val)

variable (hp : (∑ i ∈ s, (p i).val) = 1) (hq : (∑ i ∈ s, (q i).val) = 1)
include hp hq

/-- Relative entropy is nonnegative for normalized profiles. See
Theorem 2.6.3 in [CoverThomas1991] for a proof by concavity of log.
Here the tangent line at one bounds each summand from below. -/
theorem kl_pos : 0 ≤ kl s p q := by
  -- Aim for a sum of differences. Its two totals will cancel.
  have h : (∑ i ∈ s, ((p i).val - (q i).val)) ≤ kl s p q := by
    unfold kl
    apply sum_le_sum
    intro i _
    -- Bound log(q/p) above by q/p - 1. Both entries are positive.
    have h := Real.log_le_sub_one_of_pos (div_pos (q i).property (p i).property)
    rw [Real.log_div (q i).property.ne' (p i).property.ne'] at h
    -- Multiply by p and reverse the subtraction to get p log(p/q) >= p - q.
    have u := mul_le_mul_of_nonneg_left h (p i).property.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (p i).property.ne'] at u
    linarith
  -- Both sums are one, so the lower bound is zero.
  rwa [sum_sub_distrib,hp,hq,sub_self] at h

/-- The loss hidden by pooling is a sum of two relative entropies,
each weighted by the total in its own direction. -/
theorem identity {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    resolved s p q A B - loss A B = A * kl s p q + B * kl s q p := by
  -- Split the log ratio into a common term for the totals and one for the profiles.
  have step (i : ι) : loss (A*(p i).val) (B*(q i).val) =
      (A*(p i).val - B*(q i).val)*(log A-log B) +
      A*((p i).val*(log (p i).val-log (q i).val)) +
      B*((q i).val*(log (q i).val-log (p i).val)) := by
    rw [loss,log_mul ha.ne' (p i).property.ne',log_mul hb.ne' (q i).property.ne']
    -- Expand the profile term and pair each log ratio with its own flow.
    ring
  -- Sum over channels. Normalization leaves the difference of totals on the common term.
  unfold resolved
  rw [sum_congr rfl (fun i _ => step i)]
  simp only [sum_add_distrib, ← sum_mul,sum_sub_distrib, ← mul_sum,hp,hq,kl]
  -- Subtracting the pooled loss cancels precisely that term.
  unfold loss
  ring

/-- Four times the smaller total times the sum of squared differences
between square roots bounds the hidden loss from below. This detects any mismatch on s. -/
theorem lower {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    4 * min A B * (∑ i ∈ s, (√((p i).val)-√((q i).val))^2) ≤
      resolved s p q A B - loss A B := by
  -- Combine the two unweighted divergences at each index before comparing them.
  have h : 4 * (∑ i ∈ s, (√((p i).val)-√((q i).val))^2) ≤ kl s p q + kl s q p := by
    rw [mul_sum, kl, kl,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    -- The paired terms give a flow difference times a log difference.
    linarith only [sqrt_dissipation (q i) (p i)]
  -- The exact remainder has two weights. First give both terms the smaller weight.
  rw [identity s p q hp hq ha hb, mul_comm 4, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h (le_min ha.le hb.le))
  -- Each divergence is nonnegative, so restoring its own weight cannot lower the sum.
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (kl_pos s p q hp hq))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (kl_pos s q p hq hp))

/-- Pooling is lossless exactly when the normalized profiles agree on s.
Their totals need not agree. Values outside s never enter the sums. -/
theorem exact_iff {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    resolved s p q A B = loss A B ↔ ∀ i ∈ s, p i = q i := by
  constructor
  · intro e
    -- Equality makes the upper bound on the weighted sum of squares zero.
    have b := lower s p q hp hq ha hb
    rw [e,sub_self] at b
    have pos : 0 < 4 * min A B := mul_pos (by norm_num) (lt_min ha hb)
    intro i hi
    -- Each square is at most the sum. Cancel its strictly positive common weight.
    have u : (√((p i).val)-√((q i).val))^2 ≤ 0 := by
      apply le_trans (single_le_sum (s := s)
        (f := fun j => (√((p j).val)-√((q j).val))^2) (fun j _ => sq_nonneg _) hi)
      exact nonpos_of_mul_nonpos_right b pos
    -- Zero square means equal roots, and the positive entries are recovered by squaring.
    have he := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm u (sq_nonneg _)))
    apply Subtype.ext
    exact (Real.sqrt_inj (p i).property.le (q i).property.le).mp he
  · intro e
    apply sub_eq_zero.mp
    rw [identity s p q hp hq ha hb]
    -- Conversely, equal profiles give a zero log difference in every observed channel.
    have a : kl s p q = 0 := sum_eq_zero fun i hi => by simp [e i hi]
    have b : kl s q p = 0 := sum_eq_zero fun i hi => by simp [e i hi]
    rw [a,b,mul_zero,mul_zero,add_zero]

end Observations.Flux

namespace Observations.Messages
open GK Research Finset
variable {ι : Type*} [Fintype ι]

/-- Use unequal radii for the children of a counting-tree update.
Each child's log error is bounded by its own scale d times a common
radius e. The weighted budget then bounds the parent's log error by L
times e. Strict positivity of the scales is not required. -/
theorem scaled (z : GK.Pos) (x y : ι → GK.Pos) (m d : ι → ℝ)
    (hx : ∀ i, (x i).val ≤ m i) (hy : ∀ i, (y i).val ≤ m i)
    {L e : ℝ} (he : 0 ≤ e)
    (budget : ∑ i, (m i / (1+m i))*d i ≤ L)
    (child : ∀ i, |Real.log (y i).val - Real.log (x i).val| ≤ d i * e) :
    |logMessage z x - logMessage z y| ≤ L * e := by
  -- Use the imported bound for a single update and scale the budget by e >= 0.
  apply le_trans (message_error z x y m hx hy)
  apply le_trans _ (mul_le_mul_of_nonneg_right budget he)
  -- Distribute the common radius to match each child to its own guarantee.
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  -- The cap dominates a positive input, so its gain m/(1+m) preserves inequalities.
  have h : 0 < m i := lt_of_lt_of_le (x i).property (hx i)
  exact mul_le_mul_of_nonneg_left (child i) (by positivity)

/-- A numerical example for the weights. Three B children capped at 1
give total gain 3/2. One A child capped at 1/4 gives gain 1/5.
The hypotheses give a <= 3e/2 and b <= 3e/5 by substitution. As e >= 0,
we can relax the bound on a to 9e/5. Thus both outputs fit the input
bounds 3e and e scaled by 3/5. This is arithmetic on real numbers. -/
theorem two_types (a b c d : ℝ) (ha : a ≤ 3/2 * d) (hb : b ≤ 1/5 * c)
    (e : ℝ) (he : 0 ≤ e) (hc : c ≤ 3*e) (hd : d ≤ e) :
    a ≤ 3*(3/5*e) ∧ b ≤ 3/5*e := by
  constructor <;> linarith

end Observations.Messages
