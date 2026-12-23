import RankCost
import Repricing

/-! Expected information and loss of a prior comparison for a finite
experiment. The prior must be the average posterior. Report probabilities
can vanish. The hypotheses have positive probability at every report. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Rank
open Observations.Flux Bridge.Entropy
variable {I J : Type} (s : Finset I) (reports : Finset J) (w : J -> Real)
  (pre : I -> GK.Pos) (post : J -> I -> GK.Pos)

def entropy (p : I -> GK.Pos) := s.sum fun k => eta (p k).val

/-- The same correction that sharpens the price bound is the full
update cost when the two columns are probability distributions. -/
theorem correction_sum (q : I -> GK.Pos)
    (prior : s.sum (fun k => (pre k).val) = 1)
    (total : s.sum (fun k => (q k).val) = 1) :
    s.sum (fun k => Bridge.Repricing.cost (q k).val (pre k).val) = kl s q pre := by
  unfold Bridge.Repricing.cost kl
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, prior, total, sub_self,
    zero_sub, <- Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Real.log_div (pre k).property.ne' (q k).property.ne']
  ring

/-- Recenter the cost at any positive comparison distribution. The
extra cost depends on the prior and q, independently of the experiment. -/
theorem average_cost_at (q : I -> GK.Pos)
    (consistent : forall k, Membership.mem s k ->
      reports.sum (fun r => w r * (post r k).val) = (pre k).val) :
    reports.sum (fun r => w r * kl s (post r) q) =
    entropy s pre - reports.sum (fun r => w r * entropy s (post r)) + kl s pre q := by
  rw [sub_add_eq_add_sub, eq_sub_iff_add_eq, <- Finset.sum_add_distrib]
  unfold kl entropy
  simp only [Finset.mul_sum, <- Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = (reports.sum fun r => w r * (post r k).val) * (-Real.log (q k).val) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      unfold eta
      ring
    _ = _ := by rw [consistent k hk]; unfold eta; ring

/-- Expected information is the average drop in entropy. -/
theorem average_cost
    (consistent : forall k, Membership.mem s k ->
      reports.sum (fun r => w r * (post r k).val) = (pre k).val) :
    reports.sum (fun r => w r * kl s (post r) pre) =
    entropy s pre - reports.sum (fun r => w r * entropy s (post r)) := by
  simpa [kl] using average_cost_at s reports w pre post pre consistent

/-- Any normalized benchmark ranking i above j gives a certificate.
The prior remains fixed when changing the benchmark. -/
theorem comparison_bound (q : I -> GK.Pos) {i j : I}
    (hi : Membership.mem s i) (hj : Membership.mem s j)
    (ahead : (q j).val < (q i).val)
    (norm : s.sum (fun k => (q k).val) = 1)
    (hw : forall r, Membership.mem reports r -> 0 <= w r)
    (total : forall r, Membership.mem reports r ->
      s.sum (fun k => (post r k).val) = 1)
    (consistent : forall k, Membership.mem s k ->
      reports.sum (fun r => w r * (post r k).val) = (pre k).val) :
    (reports.filter (fun r => (post r i).val <= (post r j).val)).sum w * tieCost q i j <=
      entropy s pre - reports.sum (fun r => w r * entropy s (post r)) + kl s pre q := by
  rw [<- average_cost_at s reports w pre post q consistent, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro r hr
  split
  . rename_i loss
    exact mul_le_mul_of_nonneg_left
      ((least_change q hi hj norm ahead).2 _ (total r hr) loss) (hw r hr)
  exact mul_nonneg (hw r hr) (kl_pos s (post r) q (total r hr) norm)

/-- The chance of a tie or reversal times the exact tie cost cannot
exceed the information learned on average. No independence is assumed. -/
theorem reversal_bound {i j : I}
    (hi : Membership.mem s i) (hj : Membership.mem s j)
    (ahead : (pre j).val < (pre i).val)
    (norm : s.sum (fun k => (pre k).val) = 1)
    (hw : forall r, Membership.mem reports r -> 0 <= w r)
    (total : forall r, Membership.mem reports r ->
      s.sum (fun k => (post r k).val) = 1)
    (consistent : forall k, Membership.mem s k ->
      reports.sum (fun r => w r * (post r k).val) = (pre k).val) :
    (reports.filter (fun r => (post r i).val <= (post r j).val)).sum w * tieCost pre i j <=
      entropy s pre - reports.sum (fun r => w r * entropy s (post r)) := by
  simpa [kl] using comparison_bound s reports w pre post pre hi hj ahead norm hw total consistent

/-- A two-report experiment can meet the bound exactly. Use a cheapest
tie as one posterior and the benchmark itself as the other. The prior
must be their mixture with the stated report probabilities. -/
theorem attained_bound (q : I -> GK.Pos) {i j : I}
    (hi : Membership.mem s i) (hj : Membership.mem s j)
    (ahead : (q j).val < (q i).val)
    (norm : s.sum (fun k => (q k).val) = 1) :
    Exists fun tie : I -> GK.Pos =>
      s.sum (fun k => (tie k).val) = 1 /\ (tie i).val = (tie j).val /\
      forall (p : I -> GK.Pos) (b : Real), 0 <= b -> b <= 1 ->
      (forall k, Membership.mem s k ->
        b * (tie k).val + (1-b) * (q k).val = (p k).val) ->
      b * tieCost q i j =
        entropy s p - (b * entropy s tie + (1-b) * entropy s q) + kl s p q := by
  apply Exists.elim (least_change q hi hj norm ahead).1
  intro tie ht
  refine Exists.intro tie (And.intro ht.1 (And.intro ht.2.1 ?_))
  intro p b _ _ mix
  have e := average_cost_at s ({true,false} : Finset Bool)
    (fun r => if r then b else 1-b) p (fun r => if r then tie else q)
    q (by intro k hk; simpa [Finset.sum_pair] using mix k hk)
  have zero : kl s q q = 0 := by simp [kl]
  simpa [Finset.sum_pair,ht.2.2,zero] using e

end Fuller.Rank
