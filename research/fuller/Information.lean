import Synergy
import Synergetics.JointRecovery

/-! One extra bit for the whole metric class of each Twist example.
The first vacancy has the larger peak. Measure twice its taxicab
distance to the midpoint between the center and the second vacancy.

For the walk statistic compare Angriman et al. (2019), Definitions
2.1-2.2, https://arxiv.org/pdf/1910.13874#page=3. At each positive
length, subtract the walks touching a vacancy from the intact total.
Here the prediction concerns a specified pair of keys and separation.
The one-bit result does not cover arbitrary missing-site patterns. -/
set_option autoImplicit false
namespace Fuller.Information
open Synergetics Synergetics.FCC Synergetics.Coxeter
open Synergetics.Vacancy Synergetics.Vacancy.Twist

variable {m a s : Nat} {p q : FCC.Point}

def offset (k : Int) (u v : FCC.Point) : FCC.Point :=
  (k*u.1-v.1, k*u.2.1-v.2.1, k*u.2.2-v.2.2)

def score (u v : FCC.Point) := mass (offset 2 u v)
def cut (m a : Nat) := 6*m + 3*a - 2
def bit (m a : Nat) (u v : FCC.Point) : Bool := decide (cut m a < score u v)

def Compatible (m a : Nat) (u v : FCC.Point) : Prop :=
  key u = key (Twist.start m a) /\ key v = key (target m a) /\
  Frame.quadrance u v = Frame.quadrance (Twist.start m a) (target m a)

private theorem mass_eq (h : key p = key q) : mass p = mass q := by
  have aux (x : FCC.Point) : peak x + low x <= mass x := by
    unfold peak low mass
    omega
  have hp := aux p
  have hq := aux q
  simp only [key,Prod.mk.injEq] at h
  omega

theorem score_invariant (g : Signed) (u v : FCC.Point) :
    score (operate g u) (operate g v) = score u v := by
  have eq : offset 2 (operate g u) (operate g v) = operate g (offset 2 u v) := by
    apply site_injective
    rw [site_operate]
    have pointwise (x y : FCC.Point) (i : Fin 3) :
        site (offset 2 x y) i = 2 * site x i - site y i := by
      fin_cases i <;> rfl
    funext i
    rw [pointwise,site_operate,site_operate]
    unfold act
    rw [pointwise]
    split <;> ring
  unfold score
  rw [eq]
  exact mass_eq (key_operate ..)

theorem scores (e : Valid m a s) :
    score (Twist.start m a) (target m a) + 1 = cut m a /\
    score (Twist.start m a) (other m a) = cut m a + 1 := by
  simp only [Valid,score,offset,mass,Twist.start,target,other,cut] at *
  omega

/-- Even the entire sorted absolute coordinate triple of each smaller
integer probe fails. Here the coefficient of the second site is fixed. -/
theorem cheaper (e : Valid m a s) (k : Int) (lo : -1 <= k) (hi : k <= 1) :
    key (offset k (Twist.start m a) (target m a)) =
    key (offset k (Twist.start m a) (other m a)) := by
  interval_cases k <;>
    simp only [Prod.mk.injEq,key,peak,low,mass,offset,Twist.start,target,other,Valid] at * <;> omega

set_option maxHeartbeats 600000 in
/-- A fixed anchor reduces the entire class to two transverse sign choices. -/
private theorem pinned (e : Valid m a s) (h : Compatible m a (Twist.start m a) q) :
    q = target m a \/ q = other m a := by
  have hk := h.2.1
  have hd := h.2.2
  have hm := mass_eq hk
  have hx : peak q = peak (target m a) := congrArg Prod.fst hk
  have sg := Wave.signed_of_key hk
  cases sg
  rename_i g hg
  have hr := Frame.radial_operate g q
  rw [hg] at hr
  rw [Frame.polar,Frame.polar,hr] at hd
  have dot : Frame.inner (Twist.start m a) q = Frame.inner (Twist.start m a) (target m a) := by
    omega
  clear hd hr hk hg g h
  cases q
  rename_i x yz
  cases yz
  rename_i y z
  simp only [mass,peak,target] at hm hx
  have equation : 2*(m:Int)*(x+2*(m:Int)-2) = -((a:Int)*y+z) := by
    simp only [Frame.inner,Twist.start,target] at dot
    linear_combination dot
  clear dot
  have align : x = -2*(m:Int)+2 := by
    have bound : -2*(m:Int)+2 <= x := by unfold Valid at e; omega
    by_contra ne
    have d : 1 <= x+2*(m:Int)-2 := by omega
    have em := e.1
    have ea := e.2.1
    have es := e.2.2
    rcases ea with rfl|rfl
    . have em' : (14:Int) <= 2*(m:Int) := by omega
      have l := mul_le_mul_of_nonneg_right em' (show 0 <= x+2*(m:Int)-2 by omega)
      rw [equation] at l
      norm_num at l
      omega
    . have em' : (16:Int) <= 2*(m:Int) := by omega
      have l := mul_le_mul_of_nonneg_right em' (show 0 <= x+2*(m:Int)-2 by omega)
      rw [equation] at l
      norm_num at l
      omega
  subst x
  clear hx
  ring_nf at equation
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_cancel_iff] at hm
  simp only [target,other,Prod.mk.injEq]
  have ea := e.2.1
  rcases ea with rfl|rfl <;> norm_num at equation <;> simp only [true_and] <;> omega

def representative (m a : Nat) (b : Bool) := if b then other m a else target m a

/-- No promise that the unknown pair is in either of two named frames. -/
theorem classify (e : Valid m a s) (h : Compatible m a p q) :
    PairOrbit m (Twist.start m a) (representative m a (bit m a p q)) p q /\
    score p q + 1 = cut m a + 2 * (bit m a p q).toNat := by
  have hm : 0 < m := by have := e.1; omega
  have sg := Wave.signed_of_key h.1
  cases sg
  rename_i g hg
  have localData : Compatible m a (Twist.start m a) (operate g q) := by
    refine And.intro rfl (And.intro ((key_operate ..).trans h.2.1) ?_)
    exact (congrArg (fun w => Frame.quadrance w (operate g q)) hg.symm).trans
      ((Frame.quadrance_operate ..).trans h.2.2)
  have sc : score (Twist.start m a) (operate g q) = score p q := by
    rw [<- hg,score_invariant]
  have siteData := sites e
  rcases pinned e localData with l|r
  . rw [l] at sc
    have lowScore := (scores e).1
    rw [sc] at lowScore
    have b : bit m a p q = false := by unfold bit; simp only [decide_eq_false_iff_not]; omega
    rw [b]
    refine And.intro ((pair_iff_signed hm siteData.1 siteData.2.1).mpr ?_) ?_
    . exact Exists.intro (Inv.inv g) (Or.inl (And.intro (by rw [<- hg,operate_inv])
        (by rw [<- l,operate_inv])))
    . simpa using lowScore
  . rw [r] at sc
    have hiScore := (scores e).2
    rw [sc] at hiScore
    have b : bit m a p q = true := by unfold bit; simp only [decide_eq_true_eq]; omega
    rw [b]
    refine And.intro ((pair_iff_signed hm siteData.1 siteData.2.2.1).mpr ?_) ?_
    . exact Exists.intro (Inv.inv g) (Or.inl (And.intro (by rw [<- hg,operate_inv])
        (by rw [<- r,operate_inv])))
    . simp [hiScore,Nat.add_assoc]

def forecast (m a : Nat) (b : Bool) : Nat -> Nat :=
  deletedPair m (Twist.start m a) (representative m a b)

theorem predict_all (e : Valid m a s) (h : Compatible m a p q) :
    forecast m a (bit m a p q) = deletedPair m p q := by
  have hm : 0 < m := by have := e.1; omega
  have hb : Inside m (representative m a (bit m a p q)) := by
    unfold representative
    split
    . exact (sites e).2.2.1
    . exact (sites e).2.1
  have iso := ((classify e h).1).cards hm (sites e).1 hb
  funext n
  exact (crystal m).pair_card_totals iso n

/-- Any instrument can predict the first split exactly iff its output
can be decoded to this bit. Then predict_all gives every round. -/
theorem information_iff {R : Type} (e : Valid m a s) (readout : FCC.Point -> FCC.Point -> R) :
    (Exists fun f : R -> Nat => forall u v, Compatible m a u v ->
      f (readout u v) = deletedPair m u v (first m)) <->
    (Exists fun d : R -> Bool => forall u v, Compatible m a u v ->
      d (readout u v) = bit m a u v) := by
  constructor
  . intro h
    cases h
    rename_i f hf
    refine Exists.intro (fun r => decide (forecast m a false (first m) < f r)) ?_
    intro u v hv
    dsimp only
    rw [hf u v hv,<- predict_all e hv]
    cases bit m a u v
    . simp
    . exact decide_eq_true (deleted_split e)
  . intro h
    cases h
    rename_i d hd
    refine Exists.intro (fun r => forecast m a (d r) (first m)) ?_
    intro u v hv
    dsimp only
    rw [hd u v hv,predict_all e hv]

theorem left_compatible (m a : Nat) :
    Compatible m a (Twist.start m a) (target m a) :=
  And.intro rfl (And.intro rfl rfl)

theorem right_compatible (m a : Nat) :
    Compatible m a (Twist.start m a) (other m a) := by
  refine And.intro rfl (And.intro (same_key m a).symm ?_)
  unfold Frame.quadrance Twist.start other target
  ring

/-- Sharp worst-case tolerance in score units. The measurement is a real
number subject to a closed absolute error bound. -/
theorem robust_iff (e : Valid m a s) (eps : Real) :
    (Exists fun f : Real -> Nat => forall u v, Compatible m a u v ->
      forall x : Real, |x - score u v| <= eps ->
        f x = deletedPair m u v (first m)) <-> eps < 1 := by
  constructor
  . intro h
    cases h
    rename_i f hf
    by_contra! large
    have l : (score (Twist.start m a) (target m a) : Real) + 1 = cut m a := by
      exact_mod_cast (scores e).1
    have r : (score (Twist.start m a) (other m a) : Real) = cut m a + 1 := by
      exact_mod_cast (scores e).2
    have x := hf _ _ (left_compatible m a) (cut m a) (by rw [abs_le]; constructor <;> linarith)
    have y := hf _ _ (right_compatible m a) (cut m a) (by rw [abs_le]; constructor <;> linarith)
    exact (Nat.ne_of_lt (deleted_split e)) (x.symm.trans y)
  . intro small
    refine Exists.intro (fun x => forecast m a (decide ((cut m a : Real) < x)) (first m)) ?_
    intro u v hv x hx
    rw [abs_le] at hx
    have eq := (classify e hv).2
    have test : decide ((cut m a : Real) < x) = bit m a u v := by
      cases hb : bit m a u v <;> rw [hb] at eq <;> norm_num at eq
      . have z : (score u v : Real) + 1 = cut m a := by exact_mod_cast eq
        exact decide_eq_false (by linarith)
      . have z : (score u v : Real) = cut m a + 1 := by exact_mod_cast eq
        exact decide_eq_true (by linarith)
    dsimp only
    rw [test,predict_all e hv]

/-- The old channels, strengthened by all three unit-coefficient offsets. -/
structure Prior (m : Nat) where
  firstKey : Key
  secondKey : Key
  singleA : Nat -> Nat
  singleB : Nat -> Nat
  metric : Int
  spread : Rat
  joint : Fin (Twist.first m) -> Nat
  offsets : { k : Int // -1 <= k /\ k <= 1 } -> Key

noncomputable def prior (m : Nat) (u v : FCC.Point) : Prior m where
  firstKey := key u
  secondKey := key v
  singleA := deleted m u
  singleB := deleted m v
  metric := Frame.quadrance u v
  spread := RationalTrig.spread (vec u) (vec v)
  joint i := deletedPair m u v i.val
  offsets k := key (offset k.val u v)

/-- Zero additional information still fails with the full earlier record. -/
theorem prior_same (e : Valid m a s) :
    prior m (Twist.start m a) (target m a) =
    prior m (Twist.start m a) (other m a) := by
  have hs : deleted m (target m a) = deleted m (other m a) :=
    funext (deleted_invariant (sites e).2.1 (sites e).2.2.1
      (sameOrbit_of_key m (same_key m a)))
  have hj : (fun i : Fin (Twist.first m) => deletedPair m (Twist.start m a) (target m a) i.val) =
      (fun i : Fin (Twist.first m) => deletedPair m (Twist.start m a) (other m a) i.val) :=
    funext (fun i => deleted_before e i.isLt)
  have ho : (fun k : { k : Int // -1 <= k /\ k <= 1 } =>
      key (offset k.val (Twist.start m a) (target m a))) =
      (fun k => key (offset k.val (Twist.start m a) (other m a))) :=
    funext (fun k => cheaper e _ k.property.1 k.property.2)
  unfold prior
  rw [hs,hj,ho,same_key,(same_metric m a).2,(right_compatible m a).2.2]

theorem no_prediction (e : Valid m a s) :
    Not (Exists fun f : Prior m -> Nat => forall u v, Compatible m a u v ->
      f (prior m u v) = deletedPair m u v (first m)) := by
  intro h
  cases h
  rename_i f hf
  have l := hf _ _ (left_compatible m a)
  rw [prior_same e,hf _ _ (right_compatible m a)] at l
  exact (Nat.ne_of_lt (deleted_split e)) l.symm

/-- Sharp tradeoff for a noisy score alongside all earlier channels.
At the touching point of the two error intervals the old ambiguity returns. -/
theorem minimax (e : Valid m a s) (eps : Real) (r : Nat) :
    (Exists fun f : Prior m -> Real -> Nat => forall u v, Compatible m a u v ->
      forall x : Real, |x - score u v| <= eps ->
        Synergy.fits (f (prior m u v) x) (deletedPair m u v (first m)) r) <->
    eps < 1 \/ forecast m a true (first m) <= forecast m a false (first m) + 2*r := by
  constructor
  . intro h
    cases h
    rename_i f hf
    by_cases small : eps < 1
    . exact Or.inl small
    right
    have l : (score (Twist.start m a) (target m a) : Real) + 1 = cut m a := by
      exact_mod_cast (scores e).1
    have z : (score (Twist.start m a) (other m a) : Real) = cut m a + 1 := by
      exact_mod_cast (scores e).2
    have x := hf _ _ (left_compatible m a) (cut m a) (by rw [abs_le]; constructor <;> linarith)
    have y := hf _ _ (right_compatible m a) (cut m a) (by rw [abs_le]; constructor <;> linarith)
    rw [prior_same e] at x
    change deletedPair m (Twist.start m a) (other m a) (first m) <=
      deletedPair m (Twist.start m a) (target m a) (first m) + 2*r
    unfold Synergy.fits at x y
    omega
  . intro h
    rcases h with small|wide
    . have f := (robust_iff e eps).mpr small
      cases f
      rename_i f hf
      refine Exists.intro (fun _ x => f x) ?_
      intro u v hv x hx
      dsimp only
      rw [hf u v hv x hx]
      unfold Synergy.fits
      omega
    . refine Exists.intro (fun _ _ => forecast m a false (first m) + r) ?_
      intro u v hv x hx
      have order : forecast m a false (first m) < forecast m a true (first m) :=
        deleted_split e
      dsimp only
      rw [<- predict_all e hv]
      unfold Synergy.fits
      cases bit m a u v <;> omega

/-- For odd scales the exact gap is known without enumerating the graph. -/
theorem odd_tradeoff (e : Valid m 2 s) (eps : Real) (r : Nat) :
    (Exists fun f : Prior m -> Real -> Nat => forall u v, Compatible m 2 u v ->
      forall x : Real, |x - score u v| <= eps ->
        Synergy.fits (f (prior m u v) x) (deletedPair m u v (first m)) r) <->
    eps < 1 \/ deficit m s <= 2*r := by
  have h : forecast m 2 false (first m) + deficit m s = forecast m 2 true (first m) :=
    odd_deficit e
  rw [minimax e,<- h,Nat.add_le_add_iff_left]

theorem seven_tradeoff (eps : Real) (r : Nat) :
    (Exists fun f : Prior 7 -> Real -> Nat => forall u v, Compatible 7 2 u v ->
      forall x : Real, |x - score u v| <= eps ->
        Synergy.fits (f (prior 7 u v) x) (deletedPair 7 u v (first 7)) r) <->
    eps < 1 \/ 35925282264300 <= r := by
  have e : Valid 7 2 3 := by unfold Valid; decide
  refine (odd_tradeoff e eps r).trans (or_congr Iff.rfl ?_)
  rw [seven_deficit]
  omega

end Fuller.Information

#print axioms Fuller.Information.score_invariant
#print axioms Fuller.Information.scores
#print axioms Fuller.Information.cheaper
#print axioms Fuller.Information.classify
#print axioms Fuller.Information.predict_all
#print axioms Fuller.Information.information_iff
#print axioms Fuller.Information.left_compatible
#print axioms Fuller.Information.right_compatible
#print axioms Fuller.Information.robust_iff
#print axioms Fuller.Information.prior_same
#print axioms Fuller.Information.no_prediction
#print axioms Fuller.Information.minimax
#print axioms Fuller.Information.odd_tradeoff
#print axioms Fuller.Information.seven_tradeoff
