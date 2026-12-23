import Rank

/-! The cheapest way to lose a strict comparison, in posterior-to-prior
relative entropy on a finite set. All weights are positive.

Hayes (2020), https://arxiv.org/pdf/2006.04208#page=11, Theorem A.2
and (58)-(62), gives the same threshold for the two leading weights.
Before normalization both are replaced by their geometric mean.
Here `least_change` fixes any ordered pair and includes a tie as a
loss of strict order. No rule for breaking ties is needed. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Rank
open Real Observations.Flux Bridge.Dual
variable {I : Type} {s : Finset I} (pre : I -> GK.Pos) {i j : I}

/-- The information budget needed to reach a tie. -/
def tieCost (i j : I) : Real :=
  -log (1 - Bridge.Entropy.residual (pre i).val (pre j).val)

section
variable [DecidableEq I]

private def shift (i j : I) := (log (pre i).val - log (pre j).val)/2

private def score (i j k : I) : Real :=
  log (pre k).val + (if k = j then shift pre i j else 0)
    - (if k = i then shift pre i j else 0)

private theorem weights (ne : Ne i j) :
    exp (score pre i j i) = sqrt (pre i).val * sqrt (pre j).val /\
    exp (score pre i j j) = sqrt (pre i).val * sqrt (pre j).val := by
  have a := (pre i).property
  have b := (pre j).property
  have eq (x : Real) (h : x = (log (pre i).val + log (pre j).val)/2) :
      exp x = sqrt (pre i).val * sqrt (pre j).val := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (exp_pos _)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_exp, log_mul (by positivity) (by positivity),log_sqrt a.le,log_sqrt b.le,h]
    ring
  constructor <;> apply eq <;> simp [score,shift,ne,ne.symm] <;> ring

private theorem partition_eq (hi : Membership.mem s i) (hj : Membership.mem s j)
    (ne : Ne i j) (norm : s.sum (fun k => (pre k).val) = 1) :
    Z s (score pre i j) = 1 - Bridge.Entropy.residual (pre i).val (pre j).val := by
  let g := sqrt (pre i).val * sqrt (pre j).val
  have point (k : I) : exp (score pre i j k) = (pre k).val +
      (if k = i then g - (pre i).val else 0) + (if k = j then g - (pre j).val else 0) := by
    by_cases l : k = i
    . subst k
      rw [(weights pre ne).1]
      simp [ne,g]
    by_cases r : k = j
    . subst k
      rw [(weights pre ne).2]
      simp [l,g]
    simp [score,l,r,exp_log (pre k).property]
  unfold Z Bridge.Entropy.residual
  simp only [point, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hi, if_pos hj, norm]
  unfold g
  rw [sub_sq, sq_sqrt (pre i).property.le, sq_sqrt (pre j).property.le]
  ring

private theorem decompose (hi : Membership.mem s i) (hj : Membership.mem s j)
    (ne : Ne i j) (norm : s.sum (fun k => (pre k).val) = 1)
    (post : I -> GK.Pos) (total : s.sum (fun k => (post k).val) = 1) :
    kl s post pre = tieCost pre i j +
      kl s post (gibbs (Exists.intro i hi) (score pre i j)) +
      ((post j).val - (post i).val) * shift pre i j := by
  rw [<- exact_gap _ _ _ total]
  have l : GK.Maslov.smoothMax 1 s (score pre i j) = -tieCost pre i j := by
    rw [tieCost,neg_neg,<- partition_eq pre hi hj ne norm]
    simp [GK.Maslov.smoothMax,Z]
  have v : value s (score pre i j) (fun k => (post k).val) =
      -kl s post pre + ((post j).val - (post i).val) * shift pre i j := by
    have point (k : I) : (post k).val * (score pre i j k - log (post k).val) =
        -((post k).val * (log (post k).val - log (pre k).val)) +
        (if k = j then (post j).val * shift pre i j else 0) -
        (if k = i then (post i).val * shift pre i j else 0) := by
      unfold score
      split_ifs <;> subst_vars <;> ring
    unfold value kl
    simp only [point, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', if_pos hi, if_pos hj]
    ring
  rw [l,v]
  ring
end

/-- A normalized tie attains the bound. Every update that ties or
reverses the pair spends at least this much information. -/
theorem least_change (hi : Membership.mem s i) (hj : Membership.mem s j)
    (norm : s.sum (fun k => (pre k).val) = 1) (ahead : (pre j).val < (pre i).val) :
    (Exists fun post : I -> GK.Pos => s.sum (fun k => (post k).val) = 1 /\
      (post i).val = (post j).val /\ kl s post pre = tieCost pre i j) /\
    (forall post : I -> GK.Pos, s.sum (fun k => (post k).val) = 1 ->
      (post i).val <= (post j).val -> tieCost pre i j <= kl s post pre) := by
  classical
  have ne : Ne i j := by intro h; subst j; exact lt_irrefl _ ahead
  have hs : s.Nonempty := Exists.intro i hi
  let q := gibbs hs (score pre i j)
  have hq : s.sum (fun k => (q k).val) = 1 := probability hs _
  have equal : (q i).val = (q j).val := by
    unfold q gibbs
    simp only [(weights pre ne).1, (weights pre ne).2]
  constructor
  . refine Exists.intro q (And.intro hq (And.intro equal ?_))
    rw [decompose pre hi hj ne norm q hq]
    have zero : kl s q q = 0 := by simp [kl]
    change _ + kl s q q + _ = _
    rw [zero,equal,sub_self,zero_mul,add_zero,add_zero]
  intro post total changed
  rw [decompose pre hi hj ne norm post total]
  have a : 0 < shift pre i j :=
    half_pos (sub_pos.mpr (log_lt_log (pre j).property ahead))
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (kl_pos s post q total hq))
    (mul_nonneg (sub_nonneg.mpr changed) a.le)

/-- A strict ranking survives all updates within a closed budget exactly
below the tie cost. This includes equality at the boundary as a failure. -/
theorem stable_iff (hi : Membership.mem s i) (hj : Membership.mem s j)
    (norm : s.sum (fun k => (pre k).val) = 1) (ahead : (pre j).val < (pre i).val)
    (budget : Real) :
    (forall post : I -> GK.Pos, s.sum (fun k => (post k).val) = 1 ->
      kl s post pre <= budget -> (post j).val < (post i).val) <-> budget < tieCost pre i j := by
  have h := least_change pre hi hj norm ahead
  constructor
  . intro all
    apply lt_of_not_ge
    intro big
    apply Exists.elim h.1
    intro q data
    have hq := data.1
    have tie := data.2.1
    have cost := data.2.2
    exact (all q hq (cost.trans_le big)).ne tie.symm
  intro small post total paid
  exact lt_of_not_ge fun bad => (h.2 post total bad).not_gt (paid.trans_lt small)

/-- Compare the previous margin certificate with the exact threshold. -/
theorem improves_margin (hi : Membership.mem s i) (hj : Membership.mem s j)
    (norm : s.sum (fun k => (pre k).val) = 1) (ahead : (pre j).val < (pre i).val) :
    ((pre i).val - (pre j).val)^2 / 4 <= tieCost pre i j := by
  apply Exists.elim (least_change pre hi hj norm ahead).1
  intro q data
  have hq := data.1
  have tie := data.2.1
  have cost := data.2.2
  have ne : Ne i j := by intro h; subst j; exact lt_irrefl _ ahead
  have h := margin q pre hq norm hi hj ne
  rw [tie, sub_self, zero_sub, neg_sq, cost] at h
  linarith

end Fuller.Rank
