import RankNetwork
import Discovery.Code240
import Directional
import Survey
import Synergetics.KissingDesign
import Synergetics.PackingVolume

/-! A measurement design obtained by projecting a kissing configuration.
Slots are labelled, even if their projections coincide. Noise constrains
expectations. This is not a count of independent quantum preparations. -/
set_option autoImplicit false
noncomputable section
namespace Observer.PackingDesign
open Synergetics.RationalTrig Synergetics.RationalTrig.Kissing
open Finset Observer.Directional QuantumInfo.Born

abbrev Vec := Fin 8 -> Real
abbrev Slot := Fin 240

structure Code where
  p : Slot -> Vec
  unit : forall i, q (p i) = 1
  sep : forall i j, Ne i j -> dotProduct (p i) (p j) <= 1/2

theorem exists_code : Nonempty Code := by
  apply Exists.elim Synergetics.Packing.E8.kissing_lower
  intro p h
  exact Nonempty.intro (Code.mk p h.1 h.2)

def proj (c : Code) (x : Vec) (i : Slot) := dotProduct x (c.p i)

/-- The defect below the cap is (Q-y^2)*(Q-4*y^2)^2. It vanishes at
both nonzero squared projections of a code vector onto its own code. -/
private def score (Q y : Real) := 9*Q^2*y^2 - 24*Q*y^4 + 16*y^6

private theorem total (c : Code) (x : Vec) :
    univ.sum (fun i => score (q x) (proj c x i)) = 114*(q x)^3 := by
  have h := optimal_even_moments c.p c.unit c.sep (by simp) x
  simp only [score,proj,sum_add_distrib,sum_sub_distrib,<- mul_sum,h.1,h.2.1,h.2.2]
  ring

private theorem cap {Q y : Real} (h : y^2 <= Q) : score Q y <= Q^3 := by
  unfold score
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Q-4*y^2))]

private theorem weak {Q y r : Real} (h : y^2 <= Q) (low : abs y <= r) :
    score Q y <= 9*Q^2*r^2 := by
  have k := mul_self_le_mul_self (abs_nonneg _) low
  rw [<- sq,sq_abs,<- sq] at k
  have m : 0 <= 24*Q-16*y^2 := by linarith [sq_nonneg y]
  unfold score
  linarith only [mul_nonneg m (show 0 <= y^4 by positivity),
    mul_le_mul_of_nonneg_left k (show 0 <= 9*Q^2 by positivity)]

/-- A weighted count. Each missing slot costs one and an unresolved
available slot costs at most nine times its squared relative tolerance.
The noise term is conservative because it includes all available slots. -/
theorem count_bound (c : Code) (x : Vec) (hx : 0 < q x)
    (s : Finset Slot) (err : Slot -> Real) :
    114 * q x <=
      (((240-s.card : Nat) : Real) +
        ((s.filter (fun i => 2*err i < abs (proj c x i))).card : Real)) * q x +
          9 * s.sum (fun i => (2*err i)^2) := by
  have bound (i : Slot) : (proj c x i)^2 <= q x := by
    have h := gram_nonneg x (c.p i)
    rw [gram,c.unit,mul_one] at h
    exact sub_nonneg.mp h
  have avail : s.sum (fun i => score (q x) (proj c x i)) <=
      s.sum (fun i => (if 2*err i < abs (proj c x i) then (q x)^3 else 0) +
        9*(q x)^2*(2*err i)^2) := by
    apply sum_le_sum
    intro i _
    split
    . exact le_add_of_le_of_nonneg (cap (bound i)) (by positivity)
    rw [zero_add]
    exact weak (bound i) (le_of_not_gt (by assumption))
  rw [sum_add_distrib,<- sum_filter,sum_const,nsmul_eq_mul,<- mul_sum] at avail
  have lost : (SDiff.sdiff univ s).sum (fun i => score (q x) (proj c x i)) <=
      (SDiff.sdiff univ s).sum (fun _ => (q x)^3) :=
    sum_le_sum (fun i _ => cap (bound i))
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin] at lost
  have all := add_le_add lost avail
  rw [sum_sdiff (subset_univ _),total] at all
  apply le_of_mul_le_mul_left _ (pow_pos hx 2)
  linarith only [all]

variable (c : Code) {u v : Vec}

private theorem plane (hu : q u = 1) (hv : q v = 1) (orth : dotProduct u v = 0)
    (a b : Real) :
    q (HSMul.hSMul a u - HSMul.hSMul (-b) v) = a^2+b^2 := by
  rw [q_sub,q_smul,q_smul,smul_dotProduct,dotProduct_smul,orth,hu,hv]
  simp

/-- Project the probes into any orthonormal two-plane. -/
theorem physical (hu : q u = 1) (hv : q v = 1) (orth : dotProduct u v = 0)
    (i : Slot) : disk (proj c u i) (proj c v i) := by
  let a := proj c u i
  let b := proj c v i
  have h := q_nonneg (HSMul.hSMul a u - HSMul.hSMul (-b) v - c.p i)
  rw [q_sub,plane hu hv orth,c.unit,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul] at h
  unfold a b proj at h
  unfold disk proj
  linarith only [h]

/-- The observer may lack some of the 240 expected readings. The
remaining ones allow erasures, arbitrary faults and unequal error bars. -/
theorem guarantee (hu : q u = 1) (hv : q v = 1) (orth : dotProduct u v = 0)
    (s : Finset Slot) (err : Slot -> Real) (he : forall i, 0 <= err i) (e t : Nat)
    {d : Real} (hd : 0 < d) (limit : d <= 1)
    (budget : (((240-s.card : Nat) : Real) + ((e+2*t : Nat) : Real))*d^2 +
      9*s.sum (fun i => (2*err i)^2) < 114*d^2) :
    quantum s (proj c u) (proj c v) err e t d := by
  rw [quantum_iff _ _ _ _ _ _ (physical c hu hv orth) he hd limit]
  intro a b circle
  let x := HSMul.hSMul a u - HSMul.hSMul (-b) v
  have norm : q x = d^2 := (plane hu hv orth a b).trans circle
  have proj_eq (i : Slot) : proj c x i = a*proj c u i + b*proj c v i := by
    unfold proj x
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  have k := count_bound c x (by rw [norm]; positivity) s err
  simp only [norm,proj_eq] at k
  unfold clears
  by_contra! small
  have le := (Nat.cast_le.mpr small : (_ : Real) <= _)
  linarith only [budget,k,mul_le_mul_of_nonneg_right le (sq_nonneg d)]

/-- If the first axis is a code vector, the erasure and fault threshold
is exact on the full list of calibrated expectations at zero noise. -/
theorem exact_limit (i : Slot) (hv : q v = 1) (orth : dotProduct (c.p i) v = 0)
    (e t : Nat) {d : Real} (hd : 0 < d) (limit : d <= 1) :
    quantum univ (proj c (c.p i)) (proj c v) (fun _ => 0) e t d <-> e + 2*t < 114 := by
  constructor
  . intro h
    have dir := (quantum_iff _ _ _ _ _ _ (physical c (c.unit i) hv orth)
      (fun _ => le_rfl) hd limit).mp h d 0 (by ring)
    have zeros := (optimal_distribution c.p c.unit c.sep (by simp) i)
    have n : (univ.filter (fun j => proj c (c.p i) j = 0)).card = 126 := zeros.2.2.1
    have sum := card_filter_add_card_filter_not (s := univ) (fun j => proj c (c.p i) j = 0)
    rw [n,card_univ,Fintype.card_fin] at sum
    simp only [clears,mul_zero,zero_mul,add_zero,abs_pos,ne_eq,mul_eq_zero,
      hd.ne',false_or] at dir
    omega
  intro k
  apply guarantee c (c.unit i) hv orth _ _ (fun _ => le_rfl) _ _ hd limit
  have strict : ((e+2*t : Nat) : Real) < 114 := by exact_mod_cast k
  simpa [Slot] using mul_lt_mul_of_pos_right strict (sq_pos_of_pos hd)

/-- The code and a plane giving the sharp threshold both exist.
The quantifiers allow the same settings at every resolution. -/
theorem attainable :
    Exists fun x : Slot -> Real => Exists fun z : Slot -> Real =>
      (forall i, disk (x i) (z i)) /\
      forall (e t : Nat) (d : Real), 0 < d -> d <= 1 ->
        (quantum univ x z (fun _ => 0) e t d <-> e + 2*t < 114) := by
  apply Nonempty.elim exists_code
  intro k
  let i : Slot := 0
  have n := (optimal_distribution k.p k.unit k.sep (by simp) i).2.2.1
  unfold Kissing.multiplicity at n
  have pos := card_pos.mp (lt_of_lt_of_eq (by decide : 0 < 126) n.symm)
  apply Exists.elim pos
  intro j hj
  have orth := (mem_filter.mp hj).2
  exact Exists.intro _ (Exists.intro _ (And.intro (physical k (k.unit i) (k.unit j) orth)
    (fun e t _ hd limit => exact_limit k i (k.unit j) orth e t hd limit)))

/-- Choose one slot uniformly and retain its label. This is the average
gain of the labelled binary tests, not a joint entropy of 240 outcomes. -/
theorem average_gain (hu : q u = 1) (hv : q v = 1) (orth : dotProduct u v = 0)
    {p r : Real -> Real -> Real} (hp : Assignment p) (hr : Assignment r)
    {w : Real} (hw : 0 < w) (hw' : w < 1) :
    w*(1-w)*((p 1 0-r 1 0)^2 + (p 0 1-r 0 1)^2)/8 <=
      univ.sum (fun i => Fuller.Gain.gain w (p (proj c u i) (proj c v i))
        (r (proj c u i) (proj c v i))) / 240 := by
  let a := p 1 0-r 1 0
  let b := p 0 1-r 0 1
  let x := HSMul.hSMul a u - HSMul.hSMul (-b) v
  have eq : q x = a^2+b^2 := plane hu hv orth a b
  have diff (i : Slot) :
      p (proj c u i) (proj c v i) - r (proj c u i) (proj c v i) = proj c x i := by
    have h := physical c hu hv orth i
    rw [affine p hp _ _ h,affine r hr _ _ h]
    unfold proj x a b
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  have moment : univ.sum (fun i => (proj c x i)^2) = 30*(a^2+b^2) := by
    rw [<- eq]
    exact (optimal_even_moments c.p c.unit c.sep (by simp) x).1
  apply le_trans (b := univ.sum (fun i => w*(1-w)*(proj c x i)^2) / 240)
  . rw [<- mul_sum,moment]
    unfold a b
    exact le_of_eq (by ring)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  have h := physical c hu hv orth i
  rw [<- diff]
  exact Fuller.Gain.quadratic_floor hw hw' (hp.nonneg _ _ h) (at_most_one hp h)
    (hr.nonneg _ _ h) (at_most_one hr h)

/-- Count permanently hidden slots against the same budget as
erasures. All remaining slots have arrived by some finite time. -/
theorem beyond_horizon (hu : q u = 1) (hv : q v = 1) (orth : dotProduct u v = 0)
    (src : Slot -> Prod Real Real) (e t : Nat)
    {d : Real} (hd : 0 < d) (limit : d <= 1)
    (budget : 240 - (univ.filter (fun i => (src i).1 < (src i).2)).card +
      (e+2*t) < 114) :
    Exists fun T : Real => forall time, T <= time ->
      quantum (Observer.Records.available src (Observer.Survey.path time))
        (proj c u) (proj c v) (fun _ => 0) e t d := by
  apply Exists.elim (Observer.Survey.eventual_mask src)
  intro T mask
  refine Exists.intro T ?_
  intro time later
  rw [mask time later]
  apply guarantee c hu hv orth _ _ (fun _ => le_rfl) _ _ hd limit
  have k : (((240 - (univ.filter (fun i => (src i).1 < (src i).2)).card +
      (e+2*t) : Nat) : Real)) < 114 := by exact_mod_cast budget
  simpa only [Nat.cast_add,mul_zero,zero_pow (by decide : Ne (2:Nat) 0),sum_const_zero,
    add_zero] using mul_lt_mul_of_pos_right k (sq_pos_of_pos hd)

/- A control design has 240 distinct directions crowded near the center.
It does better against pure erasures but fails with small error bars. -/
def weakX (_ : Slot) : Real := 1/100
def weakZ (i : Slot) : Real := (i.val : Real)/24000

theorem weak_disk (i : Slot) : disk (weakX i) (weakZ i) := by
  have k : (i.val : Real) < 240 := by exact_mod_cast i.isLt
  unfold disk weakX weakZ
  nlinarith [sq_nonneg ((i.val : Real)-240),mul_pos (sub_pos.mpr k)
    (show 0 < 240+(i.val : Real) by positivity)]

theorem weak_exact (e t : Nat) {d : Real} (hd : 0 < d) (limit : d <= 1) :
    quantum univ weakX weakZ (fun _ => 0) e t d <-> e + 2*t < 239 := by
  rw [quantum_iff _ _ _ _ _ _ weak_disk (fun _ => le_rfl) hd limit]
  constructor
  . intro h
    have v := h 0 d (by ring)
    have le : (univ.filter (fun i : Slot =>
        2*(0:Real) < abs (0*weakX i+d*weakZ i))).card <=
        (univ.erase (0 : Slot)).card := by
      apply card_le_card
      intro i hi
      refine mem_erase.mpr (And.intro ?_ (mem_univ i))
      intro eq
      subst i
      simpa [weakZ] using (mem_filter.mp hi).2
    have k := lt_of_lt_of_le v le
    simpa [card_erase_of_mem,Slot] using k
  intro k a b eq
  have few : (univ.filter (fun i => a*weakX i+b*weakZ i = 0)).card <= 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have l := (mem_filter.mp hi).2
    have r := (mem_filter.mp hj).2
    unfold weakX weakZ at l r
    have ne : Ne b 0 := by
      intro zero
      subst b
      have : a = 0 := by linarith
      subst a
      nlinarith
    have val : (i.val : Real) = (j.val : Real) := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show b * _ = 0 from ?_)).resolve_left ne
      linarith
    exact Fin.ext (by exact_mod_cast val)
  have sum := card_filter_add_card_filter_not (s := univ)
    (fun i => a*weakX i+b*weakZ i = 0)
  rw [card_univ,Fintype.card_fin] at sum
  simp only [clears,mul_zero,abs_pos,ne_eq]
  omega

/-- Half a percentage point of error on exact probabilities suffices
to hide a pair a full unit apart for this schedule. -/
theorem weak_noisy : Not (quantum univ weakX weakZ (fun _ => 1/200) 0 0 1) := by
  rw [quantum_iff _ _ _ _ _ _ weak_disk (by intro; norm_num) zero_lt_one le_rfl]
  intro h
  have bad := h 1 0 (by norm_num)
  norm_num [clears,weakX] at bad

theorem packing_noisy (hu : q u = 1) (hv : q v = 1) (orth : dotProduct u v = 0) :
    quantum univ (proj c u) (proj c v) (fun _ => 1/200) 113 0 1 := by
  apply guarantee c hu hv orth _ _ (by intro; norm_num) _ _ zero_lt_one le_rfl
  norm_num [Slot]

open Bridge.Dual Discovery.Code240

/-- Entropy production for the edge relation at a fixed inner product. -/
def production (c : Code) (t : Real) (pre post : Slot -> GK.Pos) :=
  Discovery.Entropy.prod Prod.fst Prod.snd (Discovery.Green.weight (adj c.p t)) (ratio post pre)

/-- Either of two different graph budgets suffices on the 240 slots. -/
theorem packing_rank (c : Code) {i j : Slot} (pre post : Slot -> GK.Pos)
    (ahead : (pre j).val < (pre i).val)
    (norm : univ.sum (fun k => (pre k).val) = 1)
    (total : univ.sum (fun k => (post k).val) = 1)
    (budget : 15/406 * production c (1/2) pre post <= 8 * Fuller.Rank.tieCost pre i j \/
      107/6720 * production c 0 pre post <= 8 * Fuller.Rank.tieCost pre i j) :
    (post j).val < (post i).val := by
  have size : Fintype.card Slot = 240 := by simp [Slot]
  cases budget with
  | inl h =>
    exact Fuller.Rank.certified pre (Discovery.Green.weight_nn (adj_nn c.p (1/2))) (by norm_num : (0:Real) <= 15/406)
      ((contact_control c.p c.unit c.sep size _).mpr le_rfl) ahead norm post total h
  | inr h =>
    exact Fuller.Rank.certified pre (Discovery.Green.weight_nn (adj_nn c.p 0)) (by norm_num : (0:Real) <= 107/6720)
      ((orthogonal_control c.p c.unit c.sep size _).mpr le_rfl) ahead norm post total h

end Observer.PackingDesign
