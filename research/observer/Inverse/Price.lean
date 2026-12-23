import Inverse.Optimum

/-! A fixed schedule is observed through one aggregate bill. The
unknown is the price of a specified undirected pair; other links
cost one off the diagonal. Errors apply to the total, once. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Price
open Observer.CausalCost Observer.Optimum
variable {V : Type} {m : Nat} {a b c : V}

def target (a b x y : V) : Prop :=
  (x = a /\ y = b) \/ (x = b /\ y = a)

open scoped Classical in
def hits (a b : V) (P : Plan V 1 m) : Nat :=
  (Finset.univ.filter (fun i => target a b (P.tx i) (P.rx i))).card

def bill (a b : V) (P : Plan V 1 m) (v : Real) := cost P (hidden a b v)

theorem affine (ab : Ne a b) (P : Plan V 1 m) (v : Real) :
    bill a b P v = bill a b P 0 + (hits a b P : Real) * v := by
  classical
  let hit i := target a b (P.tx i) (P.rx i)
  have count : (hits a b P : Real) =
      Finset.univ.sum (fun i => if hit i then (1:Real) else 0) := by
    rw [Finset.sum_boole]
    rfl
  rw [count, Finset.sum_mul]
  unfold bill cost
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : hit i
  . have ne : Ne (P.tx i) (P.rx i) := by
      intro eq
      rcases h with h|h
      . exact ab (h.1.symm.trans (eq.trans h.2))
      . exact ab (h.2.symm.trans (eq.symm.trans h.1))
    rw [if_pos h]
    unfold hit target at h
    unfold Optimum.hidden
    rw [if_neg ne,if_neg ne,if_pos h,if_pos h,one_mul,zero_add]
  . rw [if_neg h, zero_mul,add_zero]
    unfold hit target at h
    unfold Optimum.hidden
    simp only [if_neg h]

theorem idle_nonneg (a b : V) (P : Plan V 1 m) : 0 <= bill a b P 0 := by
  unfold bill cost
  apply Finset.sum_nonneg
  intro i _
  unfold Optimum.hidden
  split_ifs <;> norm_num

/-- A reader outside the tested pair still needs a separate incoming bit. -/
theorem other_reader (P : Plan V 1 m) (h : Local P) (out : Ne P.src c)
    (r : Reads P c) (ca : Ne c a) (cb : Ne c b) : 1 <= bill a b P 0 := by
  classical
  let enter (i : Fin m) := P.rx i = c /\ Ne (P.tx i) c
  have k := cut P h (fun x => x = c) out (v := c) rfl r (enter)
    (fun _ l j => And.intro j l)
  rw [Nat.cast_one] at k
  apply k.trans
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : enter i
  . have e := hi.1
    rw [if_pos hi, e]
    unfold Optimum.hidden
    simp [hi.2, ca, cb]
  rw [if_neg hi]
  unfold Optimum.hidden
  split_ifs <;> norm_num

def separates (P : Plan V 1 m) (a b : V) (lo hi e : Real) : Prop :=
  Not (exists r : Real, |r - bill a b P lo| <= e /\ |r - bill a b P hi| <= e)

theorem threshold (ab : Ne a b) (P : Plan V 1 m) {lo hi : Real}
    (order : lo <= hi) (e : Real) :
    separates P a b lo hi e <-> 2*e < hits a b P * (hi-lo) := by
  have pos := mul_nonneg (show (0 : Real) <= hits a b P by positivity) (sub_nonneg.mpr order)
  have gap : bill a b P hi - bill a b P lo = hits a b P * (hi-lo) := by
    rw [affine ab P hi, affine ab P lo]
    ring
  constructor
  . intro sep
    by_contra! bad
    apply sep
    refine Exists.intro ((bill a b P hi + bill a b P lo)/2) ?_
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [bad,gap,pos]
  . intro yes common
    apply common.elim
    intro r hr
    linarith only [yes,gap,(abs_le.mp hr.1).2,(abs_le.mp hr.2).1]

/-- For distinct endpoints, lo < hi and e >= 0, the least hit count for disjoint closed error intervals. See `count_iff`. -/
def need (lo hi e : Real) : Nat := Nat.floor (2*e / (hi-lo)) + 1

variable {lo hi e : Real}

theorem count_iff (ab : Ne a b) (P : Plan V 1 m) (lt : lo < hi) (he : 0 <= e) :
    separates P a b lo hi e <-> need lo hi e <= hits a b P := by
  rw [threshold ab P lt.le, need, <- Nat.lt_iff_add_one_le,
    Nat.floor_lt (div_nonneg (by positivity : 0 <= 2*e) (sub_pos.mpr lt).le)]
  have pos := sub_pos.mpr lt
  have eq : 2*e = 2*e/(hi-lo) * (hi-lo) := (div_eq_iff pos.ne').mp rfl
  constructor
  . intro h
    exact lt_of_mul_lt_mul_right (eq.ge.trans_lt h) pos.le
  . intro h
    exact eq.trans_lt (mul_lt_mul_of_pos_right h pos)

/-- The first delivery goes to c; all remaining slots go to b. -/
def test (a b c : V) (k : Nat) : Plan V 1 (k+1) :=
  Plan.mk a (fun _ => a) (Fin.cases c (fun _ => b)) (fun p _ => p 0)

theorem test_bill (ab : Ne a b) (ca : Ne c a) (cb : Ne c b) (k : Nat) (v : Real) :
    bill a b (test a b c k) v = 1 + k*v := by
  classical
  simp [bill, cost, test, Fin.sum_univ_succ, Optimum.hidden,ab,cb,ca.symm]

theorem test_spec (a b c : V) {k : Nat} (pos : 0 < k) :
    Local (test a b c k) /\ Reads (test a b c k) b /\ Reads (test a b c k) c := by
  refine And.intro (fun _ _ _ h => (h rfl).elim) (And.intro (Or.inr ?_) (Or.inr ?_))
  . intro p q h
    funext i
    fin_cases i
    exact h (Fin.mk 0 pos).succ (by simp [test])
  . intro p q h
    funext i
    fin_cases i
    exact h 0 (by simp [test])

theorem test_hits (ab : Ne a b) (ca : Ne c a) (cb : Ne c b) (k : Nat) :
    hits a b (test a b c k) = k := by
  have h := affine ab (test a b c k) 1
  rw [test_bill ab ca cb,test_bill ab ca cb] at h
  have eq : (hits a b (test a b c k) : Real) = k := by linarith only [h]
  exact_mod_cast eq

/-- At the higher price, this is the least surcharge above the ordinary
two-unit broadcast. The schedule is fixed before observing its bill. -/
theorem broadcast (ab : Ne a b) (ca : Ne c a) (cb : Ne c b)
    (l : 1 <= lo) (lt : lo < hi) (u : hi <= 2) (he : 0 <= e) :
    let k := need lo hi e
    (forall j, forall P : Plan V 1 j, P.src = a -> Local P -> Reads P b -> Reads P c ->
      separates P a b lo hi e -> k * hi - 1 <= bill a b P hi - 2) /\
    (Local (test a b c k) /\ Reads (test a b c k) b /\ Reads (test a b c k) c) /\
    separates (test a b c k) a b lo hi e /\
    bill a b (test a b c k) hi - 2 = k * hi - 1 /\
    (forall v, lo <= v -> v <= hi -> minimumTwo (Optimum.hidden a b v) a b c) := by
  intro k
  refine And.intro ?_ (And.intro (test_spec a b c (Nat.succ_pos _))
    (And.intro ?_ (And.intro ?_ ?_)))
  . intro j P src loc _ rc sep
    have bound : (k : Real) <= hits a b P := Nat.cast_le.mpr ((count_iff ab P lt he).mp sep)
    have h := other_reader P loc (by rw [src]; exact ca.symm) rc ca cb
    rw [affine ab P hi]
    linarith only [h, mul_le_mul_of_nonneg_right bound (by linarith : 0 <= hi)]
  . rw [count_iff ab _ lt he,test_hits ab ca cb]
  . rw [test_bill ab ca cb]
    ring
  . intro v lv vh
    exact (hidden_minimum a b (l.trans lv) (vh.trans u)).2.2.2.2 a b c ab cb.symm ca

def probe (a b : V) (k : Nat) : Plan V 1 k :=
  Plan.mk a (fun _ => a) (fun _ => b) (fun p _ => p 0)

theorem standalone (ab : Ne a b) (lt : lo < hi) (pos : 0 < hi) (he : 0 <= e) :
    let k := need lo hi e
    (forall j, forall P : Plan V 1 j, separates P a b lo hi e -> k * hi <= bill a b P hi) /\
    Local (probe a b k) /\ Reads (probe a b k) b /\ separates (probe a b k) a b lo hi e /\
    bill a b (probe a b k) hi = k * hi := by
  intro k
  have cost_eq (v) : bill a b (probe a b k) v = k*v := by
    simp [bill,cost,probe,Optimum.hidden,ab]
  refine And.intro ?_ (And.intro (fun _ _ _ h => (h rfl).elim)
    (And.intro (Or.inr ?_) (And.intro ?_ (cost_eq hi))))
  . intro j P sep
    have bound : (k : Real) <= hits a b P := Nat.cast_le.mpr ((count_iff ab P lt he).mp sep)
    rw [affine ab P hi]
    exact (mul_le_mul_of_nonneg_right bound pos.le).trans
      (le_add_of_nonneg_left (idle_nonneg _ _ _))
  . intro p q h
    funext i
    fin_cases i
    exact h (Fin.mk 0 (Nat.succ_pos _)) rfl
  . rw [count_iff ab _ lt he]
    have eq := affine ab (probe a b k) 1
    rw [cost_eq,cost_eq,mul_zero,zero_add,mul_one,mul_one] at eq
    exact Nat.cast_le.mp eq.le

/-- With a separate adversarial error allowance for each use, a
fixed positive resolution floor survives unlimited repetitions. -/
theorem per_use (ab : Ne a b) (P : Plan V 1 m) (lt : lo < hi) (e : Real) :
    separates P a b lo hi (hits a b P * e) <->
      0 < hits a b P /\ 2 * e < hi - lo := by
  rw [threshold ab P lt.le, mul_left_comm (2 : Real)]
  constructor
  . intro h
    have pos : 0 < hits a b P := by
      by_contra! n
      rw [Nat.eq_zero_of_le_zero n,Nat.cast_zero,zero_mul,zero_mul] at h
      exact lt_irrefl _ h
    exact And.intro pos (lt_of_mul_lt_mul_left h (by positivity))
  . intro h
    exact mul_lt_mul_of_pos_left h.2 (by exact_mod_cast h.1)

end Observer.Price
