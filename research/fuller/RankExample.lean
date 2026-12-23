import RankExperiment
import LogBound

/-! A finite experiment with prior 90:10 and expected gain at most
0.05 nats. A loss probability of 8.30 percent is feasible, but 8.31
percent is impossible. The gasket log estimate certifies both endpoints. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Rank.Example
open Real Observations.Flux SGAttainment

def prior (i : Bool) : GK.Pos :=
  if i then Subtype.mk (9/10) (by norm_num) else Subtype.mk (1/10) (by norm_num)

-- Solve for the second posterior when a tie occurs with probability 0.083.
def other (i : Bool) : GK.Pos :=
  if i then Subtype.mk (1717/1834) (by norm_num) else Subtype.mk (117/1834) (by norm_num)

abbrev hypotheses : Finset Bool := {true,false}

private theorem ahead : (other false).val < (other true).val := by norm_num [other]
private theorem total : hypotheses.sum (fun k => (other k).val) = 1 := by
  norm_num [hypotheses,Finset.sum_pair,other]

private def cost (b : Real) :=
  b * tieCost other true false - kl hypotheses prior other

private theorem expand_cost (b : Real) :
    cost b = (9/10-b/2)*log ((1717/1834)/(9/10)) +
      (1/10-b/2)*log ((117/1834)/(1/10)) + b*log (5/3) := by
  have z : 1 - Bridge.Entropy.residual (other true).val (other false).val =
      2 * sqrt (other true).val * sqrt (other false).val := by
    have t := total
    rw [hypotheses,Finset.sum_pair (by decide : Ne true false)] at t
    rw [Bridge.Entropy.residual,sub_sq,sq_sqrt (other true).property.le,
      sq_sqrt (other false).property.le]
    linarith
  have e : 2 * log (5/3) = -(2 * log 2 + log (9/10) + log (1/10)) := by
    rw [show (2:Real) * log (5/3) = log ((5/3)^2) by rw [log_pow]; norm_num,
        show (2:Real) * log 2 = log ((2:Real)^2) by rw [log_pow]; norm_num,
        <- log_mul (by norm_num) (by norm_num), <- log_mul (by norm_num) (by norm_num),
        <- log_inv]
    norm_num
  have ht := (other true).property
  have hf := (other false).property
  rw [cost,tieCost,z,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_sqrt (other true).property.le,
    log_sqrt (other false).property.le,kl,Finset.sum_pair (by decide : Ne true false),
    log_div (by norm_num : Ne (1717/1834:Real) 0) (by norm_num : Ne (9/10:Real) 0),
    log_div (by norm_num : Ne (117/1834:Real) 0) (by norm_num : Ne (1/10:Real) 0)]
  simp only [prior,other,if_true,Bool.false_eq_true,if_false]
  linarith only [congrArg (fun x : Real => b*x) e]

set_option maxHeartbeats 1500000 in
private theorem bracket : cost (83/1000) < 1/20 /\ 1/20 < cost (831/10000) := by
  have bounds (x : Real) (h : 0 < x) : bound x <= log x /\ log x <= -bound (Inv.inv x) := by
    have a := log_bound (inv_pos.mpr h)
    rw [log_inv] at a
    exact And.intro (log_bound h) (by linarith)
  have a := bounds ((1717/1834)/(9/10)) (by norm_num)
  have b := bounds ((117/1834)/(1/10)) (by norm_num)
  have c := bounds (5/3) (by norm_num)
  rw [expand_cost,expand_cost]
  norm_num [bound] at a b c
  norm_num
  constructor <;> linarith

/-- Every consistent finite experiment within budget loses the strict
lead on less than 8.31 percent of its report probability. -/
theorem upper {J : Type} (reports : Finset J) (w : J -> Real) (post : J -> Bool -> GK.Pos)
    (hw : forall r, Membership.mem reports r -> 0 <= w r)
    (norm : forall r, Membership.mem reports r -> hypotheses.sum (fun k => (post r k).val) = 1)
    (mix : forall k, Membership.mem hypotheses k ->
      reports.sum (fun r => w r * (post r k).val) = (prior k).val)
    (budget : entropy hypotheses prior - reports.sum (fun r => w r * entropy hypotheses (post r)) <= 1/20) :
    (reports.filter (fun r => (post r true).val <= (post r false).val)).sum w < 831/10000 := by
  have h := comparison_bound hypotheses reports w prior post other (by simp [hypotheses]) (by simp [hypotheses])
    ahead total hw norm mix
  have pos := improves_margin other (by simp [hypotheses] : Membership.mem hypotheses true)
    (by simp [hypotheses] : Membership.mem hypotheses false) total ahead
  have big := bracket.2
  unfold cost at big
  apply lt_of_mul_lt_mul_right _ (le_trans (by positivity) pos)
  linarith only [big,h,budget]

/-- A tie report of weight 8.30 percent and the strictly ordered
posterior 'other' for the rest give the stated prior within budget. -/
theorem feasible : Exists fun tie : Bool -> GK.Pos =>
    hypotheses.sum (fun k => (tie k).val) = 1 /\ (tie true).val = (tie false).val /\
    (forall k, 83/1000 * (tie k).val + 917/1000 * (other k).val = (prior k).val) /\
    entropy hypotheses prior - (83/1000 * entropy hypotheses tie + 917/1000 * entropy hypotheses other) < 1/20 := by
  apply Exists.elim (attained_bound hypotheses other (by simp [hypotheses]) (by simp [hypotheses]) ahead total)
  intro tie data
  have norm := data.1
  have eq := data.2.1
  have cert := data.2.2
  have mix (k : Bool) : 83/1000 * (tie k).val + 917/1000 * (other k).val = (prior k).val := by
    rw [hypotheses,Finset.sum_pair (by decide : Ne true false)] at norm
    cases k <;> norm_num [other,prior] <;> linarith
  refine Exists.intro tie (And.intro norm (And.intro eq (And.intro mix ?_)))
  have h := cert prior (83/1000) (by norm_num) (by norm_num)
    (by intro k _; rw [show (1:Real)-83/1000 = 917/1000 by norm_num]; exact mix k)
  have small := bracket.1
  unfold cost at small
  linarith only [small,h]

end Fuller.Rank.Example
