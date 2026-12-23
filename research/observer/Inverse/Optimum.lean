import CausalCost

/-! A minimum distribution bill can hide an expensive link even if all
triples are measured and any site may act as a relay. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Optimum
open Observer.CausalCost

variable {V : Type}

def minimumTwo (D : V -> V -> Real) (x y z : V) : Prop :=
  (forall m, forall P : Plan V 1 m, P.src = x -> Local P -> Reads P y -> Reads P z ->
    2 <= cost P D) /\
  exists P : Plan V 1 2, P.src = x /\ Local P /\ Reads P y /\ Reads P z /\ cost P D = 2

private theorem incoming {k : Nat} (P : Plan V 1 k) (h : Local P) {v : V}
    (a : Ne P.src v) (r : Reads P v) : exists i, P.rx i = v /\ Ne (P.tx i) v := by
  by_contra none
  let x : Fin 1 -> Bool := fun _ => false
  let y : Fin 1 -> Bool := fun _ => true
  have e : x = y := by
    apply (r.resolve_left a.symm)
    intro i hi
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have eq : P.tx i = v := by
        by_contra bad
        exact none (Exists.intro i (And.intro hi bad))
      apply h i x y (fun same => a (same.symm.trans eq))
      intro j lt prev
      exact ih j lt (prev.trans eq)
  exact Bool.false_ne_true (congrFun e 0)

private theorem floor_two {D : V -> V -> Real} (zero : forall x, D x x = 0)
    (low : forall x y, Ne x y -> 1 <= D x y) {k : Nat} (P : Plan V 1 k)
    (h : Local P) {y z : V} (a : Ne P.src y) (b : Ne P.src z) (c : Ne y z)
    (ry : Reads P y) (rz : Reads P z) : 2 <= cost P D := by
  apply (incoming P h a ry).elim
  intro i hi
  apply (incoming P h b rz).elim
  intro j hj
  have ne : Ne i j := fun e => c (hi.1.symm.trans ((congrArg P.rx e).trans hj.1))
  let f (k) := D (P.tx k) (P.rx k)
  have nn (k) : 0 <= f k := by
    unfold f
    by_cases e : P.tx k = P.rx k
    . rw [e, zero]
    exact zero_le_one.trans (low _ _ e)
  have one : 1 <= f i := low _ _ (fun e => hi.2 (e.trans hi.1))
  have two : 1 <= f j := low _ _ (fun e => hj.2 (e.trans hj.1))
  have bound := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset (Fin k))) (f := f) (fun k _ _ => nn k)
  rw [Finset.sum_pair ne] at bound
  change 2 <= Finset.univ.sum f
  linarith only [one,two,bound]

private theorem send {D : V -> V -> Real} {x y z r : V} (a : D x y = 1)
    (b : D r z = 1) (route : r = x \/ r = y) :
    exists P : Plan V 1 2, P.src = x /\ Local P /\ Reads P y /\ Reads P z /\ cost P D = 2 := by
  let P : Plan V 1 2 := Plan.mk x ![x,r] ![y,z] (fun p _ => p 0)
  refine Exists.intro P (And.intro rfl (And.intro ?_ (And.intro (Or.inr ?_)
    (And.intro (Or.inr ?_) ?_))))
  . intro i u v ne heard
    fin_cases i
    . exact (ne rfl).elim
    . exact heard 0 (by decide) (route.resolve_left ne).symm
  . intro u v eq
    funext i
    fin_cases i
    exact eq 0 rfl
  . intro u v eq
    funext i
    fin_cases i
    exact eq 1 rfl
  . simp [P, cost, Fin.sum_univ_succ, a,b]
    norm_num

open scoped Classical in
def hidden (a b : V) (v : Real) (x y : V) : Real :=
  if x = y then 0 else if (x = a /\ y = b) \/ (x = b /\ y = a) then v else 1

theorem hidden_minimum (a b : V) {v : Real} (l : 1 <= v) (u : v <= 2) :
    (forall x, hidden a b v x x = 0) /\
    (forall x y, Ne x y -> 1 <= hidden a b v x y) /\
    (forall x y, hidden a b v x y = hidden a b v y x) /\
    (forall x y z, hidden a b v x z <= hidden a b v x y + hidden a b v y z) /\ forall x y z, Ne x y -> Ne y z -> Ne z x ->
      minimumTwo (hidden a b v) x y z := by
  classical
  let D := hidden a b v
  have low (x y) (ne : Ne x y) : 1 <= D x y := by simp [D, hidden,ne]; split <;> linarith
  have zero (x) : D x x = 0 := by simp [D,hidden]
  have top (x y) : D x y <= 2 := by unfold D hidden; split_ifs <;> linarith
  have sym (x y) : D x y = D y x := by
    unfold D hidden
    have e : ((y = a /\ x = b) \/ (y = b /\ x = a)) =
        ((x = a /\ y = b) \/ (x = b /\ y = a)) := by apply propext; tauto
    simp only [e, show (y = x) = (x = y) from propext eq_comm]
  refine And.intro zero (And.intro low (And.intro sym (And.intro ?_ ?_)))
  . intro x y z
    change D x z <= D x y + D y z
    by_cases e : x = y
    . rw [e,zero,zero_add]
    by_cases f : y = z
    . rw [f,zero,add_zero]
    linarith only [low x y e,low y z f,top x z]
  intro x y z xy yz zx
  constructor
  . intro k P src h ry rz
    exact floor_two zero low P h (by rw [src]; exact xy) (by rw [src]; exact zx.symm) yz ry rz
  have cases' : (D x y = 1 /\ D x z = 1) \/ (D x y = 1 /\ D y z = 1) \/
      (D x z = 1 /\ D z y = 1) := by
    have spare (i j k : V) (ij : Ne i j) (ik : Ne i k) (jk : Ne j k)
        (miss : Ne (D i j) 1) : D i k = 1 := by
      unfold D hidden at miss
      unfold D hidden
      rw [if_neg ij] at miss
      rw [if_neg ik]
      by_cases h : (i = a /\ j = b) \/ (i = b /\ j = a)
      . have cut : Not ((i = a /\ k = b) \/ (i = b /\ k = a)) := by grind only
        rw [if_neg cut]
      . exact (miss (if_neg h)).elim
    by_cases l1 : D x y = 1
    . by_cases l2 : D x z = 1
      . exact Or.inl (And.intro l1 l2)
      . exact Or.inr (Or.inl (And.intro l1 (by
          rw [sym y z]
          exact spare z x y zx yz.symm xy (by rw [sym z x]; exact l2))))
    . exact Or.inr (Or.inr (And.intro (spare x y z xy zx.symm yz l1) (by
        rw [sym z y]
        exact spare y x z xy.symm yz zx.symm (by rw [sym y x]; exact l1))))
  rcases cases' with h|h|h
  . exact send h.1 h.2 (Or.inl rfl)
  . exact send h.1 h.2 (Or.inr rfl)
  . apply (send h.1 h.2 (Or.inr rfl)).elim
    intro P hp
    exact Exists.intro P (And.intro hp.1 (And.intro hp.2.1
      (And.intro hp.2.2.2.1 (And.intro hp.2.2.1 hp.2.2.2.2))))

theorem hidden_separation (a b c : V) (ab : Ne a b) (bc : Ne b c) (ca : Ne c a) :
    hidden a b 1 a b + hidden a b 1 b c + hidden a b 1 c a = 3 /\
    hidden a b 2 a b + hidden a b 2 b c + hidden a b 2 c a = 4 := by
  norm_num [hidden,ab,bc,ca,ab.symm,bc.symm,ca.symm]

end Observer.Optimum
