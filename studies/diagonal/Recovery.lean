import Inverse.Hole

set_option autoImplicit false
noncomputable section
namespace Observer.Hole
open Observer.CausalCost Observer.Optimum Observer.Price

variable {m : Nat} {e : Real}

def diagonals (P : Plan Site 1 m) : Nat :=
  (Finset.univ.filter fun i => P.tx i != P.rx i && (P.tx i).1 == (P.rx i).1).card

def resolves (P : Plan Site 1 m) (err : Real) : Prop :=
  Not (exists r : Real, |r - cost P unit| <= err /\ |r - cost P square| <= err)

theorem gap (P : Plan Site 1 m) :
    cost P square - cost P unit = diagonals P := by
  unfold cost diagonals
  rw [<- Finset.sum_sub_distrib, <- Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  simp [unit, Optimum.hidden, square]
  split_ifs <;> simp_all; norm_num

theorem resolves_iff (P : Plan Site 1 m) (he : 0 <= e) :
    resolves P e <-> need 1 2 e <= diagonals P := by
  have pos : (0 : Real) <= diagonals P := by positivity
  rw [need, show (2 : Real) - 1 = 1 by norm_num, div_one, <- Nat.lt_iff_add_one_le,
    Nat.floor_lt (show 0 <= 2*e by positivity)]
  constructor
  . intro sep
    by_contra! bad
    apply sep
    refine Exists.intro ((cost P square + cost P unit)/2) ?_
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [gap P, bad, pos]
  . intro yes common
    apply common.elim
    intro r hr
    have l := hr.1
    have h := hr.2
    linarith only [gap P, yes, (abs_le.mp l).2, (abs_le.mp h).1]

theorem side (P : Plan Site 1 m) (src : P.src = a) (loc : Local P) (rb : Reads P b) :
    1 <= 2 * cost P unit - cost P square := by
  have h := cut P loc (fun x => x.1 = true) (by rw [src]; decide)
    (v := b) rfl rb (fun i => (P.tx i).1 != (P.rx i).1)
    (by intro i l r; exact bne_iff_ne.mpr (fun eq => l (eq.trans r)))
  rw [Nat.cast_one] at h
  apply h.trans
  unfold cost
  rw [Finset.mul_sum, <- Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp [unit, Optimum.hidden, square]
  split_ifs <;> simp_all; norm_num

theorem bills (k : Nat) :
    cost (test a c b k) unit = 1 + k /\ cost (test a c b k) square = 1 + 2*k := by
  norm_num [cost, test, Fin.sum_univ_succ, unit, Optimum.hidden, square, a,b,c,mul_comm]

theorem exact_surcharge (he : 0 <= e) :
    let k := need 1 2 e
    let T := test a c b k
    (minimumTwo unit a b c /\ minimumTwo square a b c) /\
    (forall j, forall P : Plan Site 1 j, P.src = a -> Local P -> Reads P b -> Reads P c ->
      resolves P e -> 2 * (k : Real) - 1 <= max (cost P unit) (cost P square) - 2) /\
    T.src = a /\ Local T /\ Reads T b /\ Reads T c /\ resolves T e /\
    max (cost T unit) (cost T square) - 2 = 2 * (k : Real) - 1 := by
  intro k T
  have ht := test_spec a c b (k := k) (Nat.succ_pos _)
  have hh := bills k
  refine And.intro (same_minimum a b c (by decide) (by decide) (by decide))
    (And.intro ?_ (And.intro rfl (And.intro ht.1 (And.intro ht.2.2 (And.intro ht.2.1
      (And.intro ?_ ?_))))))
  . intro j P src loc rb _ sep
    have count : k <= diagonals P := (resolves_iff P he).mp sep
    have le : (k : Real) <= diagonals P := by exact_mod_cast count
    linarith only [side P src loc rb, gap P, le, le_max_right (cost P unit) (cost P square)]
  . apply (resolves_iff T he).mpr
    have eq : (k : Real) = diagonals T := by
      unfold T
      linarith only [gap (test a c b k), hh.1, hh.2]
    change k <= diagonals T
    exact_mod_cast eq.le
  . unfold T
    rw [hh.1, hh.2, max_eq_right (by linarith [(Nat.cast_nonneg k : (0 : Real) <= k)])]
    ring

#print axioms gap
#print axioms resolves_iff
#print axioms side
#print axioms exact_surcharge
#print axioms filling
end Observer.Hole
