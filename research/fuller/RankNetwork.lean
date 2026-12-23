import Discovery.SharpLSI
import RankCost
import Discovery.Resistance

/-! Two costs of changing a comparison on a network of hypotheses.
The graph and nonnegative conductances are inputs. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Rank
open Finset Real Bridge.Dual Observations.Flux Discovery.Entropy
variable {I E : Type} [Fintype I] [Fintype E] {a b : E -> I} {w : E -> Real}
    {i j : I} (pre : I -> GK.Pos)

def evidence (post : I -> GK.Pos) (k : I) :=
  log (post k).val - log (pre k).val

/-- Rescale an arbitrary graph potential to tie the two hypotheses.
The softmax normalizer cancels from every edge difference. -/
private theorem make_tie (a b : E -> I) (w : E -> Real) (f : I -> Real)
    (ne : Ne (f i) (f j)) :
    let t := (log (pre i).val - log (pre j).val) / (f i - f j)
    Exists fun post : I -> GK.Pos =>
      univ.sum (fun k => (post k).val) = 1 /\ (post i).val = (post j).val /\
      energy a b w (evidence pre post) = t^2 * energy a b w f := by
  intro t
  let x := fun k => log (pre k).val - t*f k
  have hs : (univ : Finset I).Nonempty := Exists.intro i (mem_univ _)
  let q := gibbs hs x
  refine Exists.intro q (And.intro (probability hs x) (And.intro ?_ ?_))
  . have h : t*(f i-f j) = log (pre i).val - log (pre j).val := by
      unfold t
      field_simp [sub_ne_zero.mpr ne]
    apply log_injOn_pos (Set.mem_Ioi.mpr (q i).property) (Set.mem_Ioi.mpr (q j).property)
    unfold q
    rw [log_gibbs,log_gibbs]
    unfold x
    linarith only [h]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold evidence q
  rw [log_gibbs,log_gibbs]
  unfold x
  ring

/-- The best coefficient for all normalized updates that lose the
comparison is the pair resistance. The converse needs only updates
that tie it. Normalizing the prior is unnecessary for log odds. -/
theorem resistance_iff (hw : forall e, 0 <= w e) (path : Linked a b w i j)
    (ahead : (pre j).val < (pre i).val) (C : Real) (hc : 0 <= C) :
    (forall post : I -> GK.Pos, univ.sum (fun k => (post k).val) = 1 ->
      (post i).val <= (post j).val ->
      (log (pre i).val - log (pre j).val)^2 <= C * energy a b w (evidence pre post)) <->
    resistance a b w i j <= C := by
  have ne : Ne i j := by intro h; subst j; exact lt_irrefl _ ahead
  have lead := log_lt_log (pre j).property ahead
  rw [<- (resistance_spec hw path ne).2 C]
  constructor
  . intro lower f
    by_cases eq : f i = f j
    . rw [eq,sub_self,zero_pow (by decide : Ne (2:Nat) 0)]
      exact mul_nonneg hc (energy_nonneg a b hw f)
    apply Exists.elim (make_tie pre a b w f eq)
    intro q data
    have bound := lower q data.1 data.2.1.le
    rw [data.2.2] at bound
    let t := (log (pre i).val - log (pre j).val)/(f i-f j)
    have ht : Ne t 0 := div_ne_zero (sub_ne_zero.mpr lead.ne') (sub_ne_zero.mpr eq)
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ht)
    rw [<- mul_pow, show t*(f i-f j) = log (pre i).val - log (pre j).val by
      unfold t; field_simp [sub_ne_zero.mpr eq], mul_left_comm]
    exact bound
  intro control q _ loss
  have weak := log_le_log (q i).property loss
  refine le_trans ?_ (control (evidence pre q))
  rw [sub_sq_comm (evidence pre q i)]
  rw [pow_two,pow_two]
  apply mul_self_le_mul_self (sub_nonneg.mpr lead.le)
  unfold evidence
  linarith

/-- A uniform comparison certificate suffices, including equality in
the production budget. No diameter computation is needed. -/
theorem certified (hw : forall e, 0 <= w e)
    {r : Real} (hr : 0 <= r) (ctrl : Controls a b w r) (ahead : (pre j).val < (pre i).val)
    (norm : univ.sum (fun k => (pre k).val) = 1)
    (post : I -> GK.Pos) (total : univ.sum (fun k => (post k).val) = 1)
    (budget : r * Discovery.Entropy.prod a b w (ratio post pre) <=
      8 * tieCost pre i j) :
    (post j).val < (post i).val := by
  have bound := uniform_upper hw hr ctrl
    (normalized univ post pre total norm)
  rw [<- kl_entropy] at bound
  by_contra! loss
  have low := (least_change pre (mem_univ _) (mem_univ _) norm ahead).2 post total loss
  have zero := bound.2 (by linarith only [budget,bound.1,low])
  have pos : 0 < tieCost pre i j :=
    lt_of_lt_of_le (by exact div_pos (sq_pos_of_pos (sub_pos.mpr ahead)) (by norm_num))
      (improves_margin pre (mem_univ _) (mem_univ _) norm ahead)
  linarith only [pos,low,zero]

/-- For a connected graph, the resistance diameter and entropy
production certify a strict ranking. Even equality in the budget
is safe because equality in uniform_upper forces zero entropy. -/
theorem production_stable [Nontrivial I] (hw : forall e, 0 <= w e)
    (conn : Connected a b w) (ahead : (pre j).val < (pre i).val)
    (norm : univ.sum (fun k => (pre k).val) = 1)
    (post : I -> GK.Pos) (total : univ.sum (fun k => (post k).val) = 1)
    (budget : diameter a b w * Discovery.Entropy.prod a b w (ratio post pre) <=
      8 * tieCost pre i j) :
    (post j).val < (post i).val := by
  have spec := diameter_spec hw conn
  exact certified pre hw spec.1.le ((spec.2 _).mpr le_rfl) ahead norm post total budget

/-- Use a nominal diameter and edge floor instead of the actual diameter.
The production bound still uses the actual conductances. -/
theorem nominal_stable [Nontrivial I] {w0 : E -> Real} {t : Real}
    (hw0 : forall e, 0 <= w0 e) (ht : 0 < t) (dom : forall e, t * w0 e <= w e)
    (conn : Connected a b w0) (ahead : (pre j).val < (pre i).val)
    (norm : univ.sum (fun k => (pre k).val) = 1)
    (post : I -> GK.Pos) (total : univ.sum (fun k => (post k).val) = 1)
    (budget : diameter a b w0 * Discovery.Entropy.prod a b w (ratio post pre) <=
      t * (8 * tieCost pre i j)) :
    (post j).val < (post i).val := by
  have hw := fun e => (mul_nonneg ht.le (hw0 e)).trans (dom e)
  apply production_stable pre hw (connected_dom ht dom conn) ahead norm post total
  apply le_of_mul_le_mul_left _ ht
  rw [<- mul_assoc]
  exact (mul_le_mul_of_nonneg_right (robust_rate hw0 ht dom conn).1
    (prod_nonneg a b hw (ratio post pre))).trans budget

/-- A loss bound for all normalized updates is equivalent to the
pair entropy bound for all fields with the two-point normalization. -/
theorem ranking_iff_pair (hw : forall e, 0 <= w e) (path : Linked a b w i j)
    (ahead : (pre j).val < (pre i).val) (C : Real) (hc : 0 <= C) :
    (forall post : I -> GK.Pos, univ.sum (fun k => (post k).val) = 1 ->
      (post i).val <= (post j).val ->
      (log (pre i).val - log (pre j).val)^2 <= C * energy a b w (evidence pre post)) <->
    (forall u : I -> GK.Pos, (u i).val + (u j).val = 2 ->
      8 * pairEntropy i j u <= C * Discovery.Entropy.prod a b w u) := by
  have ne : Ne i j := by intro eq; subst j; exact lt_irrefl _ ahead
  rw [resistance_iff pre hw path ahead C hc, pair_equiv hw hc ne, (resistance_spec hw path ne).2]

end Fuller.Rank
