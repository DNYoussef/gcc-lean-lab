import Inverse.Loop

/-! Finite-scale diagnostics on the measured labels. No ambient space is used.
The packing-to-covering bounds assume a metric. The example proves its axioms. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Intrinsic
open Observer.Loop
open scoped Classical

variable {V : Type} {D E : V -> V -> Real} {e R s t : Real} {A : Finset V}

def Near (D E : V -> V -> Real) (e : Real) : Prop :=
  forall x y, |D x y - E x y| <= e

theorem Near.symm (h : Near D E e) : Near E D e := by
  intro x y
  rw [abs_sub_comm]
  exact h x y

/-- Closed Vietoris-Rips convention, with the empty face included. -/
def Rips (D : V -> V -> Real) (t : Real) (A : Finset V) : Prop :=
  forall x, Membership.mem A x -> forall y, Membership.mem A y -> D x y <= t

theorem Near.rips (h : Near D E e) (a : Rips D t A) : Rips E (t+e) A := by
  intro x hx y hy
  linarith only [(abs_le.mp (h x y)).1, a x hx y hy]

/-- A gap in observed prices certifies the entire complex at one scale. -/
theorem Near.rips_iff (h : Near D E e)
    (gap : forall x y, D x y <= t-e \/ t+e < D x y) :
    Rips D t A <-> Rips E t A := by
  have same (x y : V) : D x y <= t <-> E x y <= t := by
    have b := abs_le.mp (h x y)
    rcases gap x y with g | g <;> constructor <;> intro a <;> linarith
  unfold Rips
  simp_rw [same]

/-- Four-point convention with twice the hyperbolicity constant. -/
def FourPoint (D : V -> V -> Real) (t : Real) : Prop :=
  forall a b c d, D a c + D b d <=
    max (D a b + D c d) (D a d + D b c) + 2*t

theorem Near.four (h : Near D E e) (p : FourPoint D t) : FourPoint E (t+2*e) := by
  intro a b c d
  have l := p a b c d
  rcases le_total (D a b + D c d) (D a d + D b c) with u | u
  . rw [max_eq_right u] at l
    linarith only [l, (abs_le.mp (h a c)).1, (abs_le.mp (h b d)).1,
      (abs_le.mp (h a d)).2, (abs_le.mp (h b c)).2,
      le_max_right (E a b + E c d) (E a d + E b c)]
  . rw [max_eq_left u] at l
    linarith only [l, (abs_le.mp (h a c)).1, (abs_le.mp (h b d)).1,
      (abs_le.mp (h a b)).2, (abs_le.mp (h c d)).2,
      le_max_left (E a b + E c d) (E a d + E b c)]

def Packed (D : V -> V -> Real) (x : V) (R s : Real) (A : Finset V) : Prop :=
  (forall y, Membership.mem A y -> D x y <= R) /\
  forall y, Membership.mem A y -> forall z, Membership.mem A z -> Ne y z -> s < D y z

def Covers (D : V -> V -> Real) (x : V) (R s : Real) (A : Finset V) : Prop :=
  forall y, D x y <= R -> exists z, Membership.mem A z /\ D z y <= s

variable [Fintype V]

private def packs (D : V -> V -> Real) (x : V) (R s : Real) :=
  Finset.univ.filter (Packed D x R s)

def packing (D : V -> V -> Real) (x : V) (R s : Real) : Nat :=
  (packs D x R s).sup Finset.card

theorem Packed.le_packing {x : V} (a : Packed D x R s A) :
    A.card <= packing D x R s :=
  Finset.le_sup (s := packs D x R s) (f := Finset.card)
    (Finset.mem_filter.mpr (And.intro (Finset.mem_univ A) a))

theorem attained (D : V -> V -> Real) (x : V) (R s : Real) :
    exists A, Packed D x R s A /\ A.card = packing D x R s := by
  have ne : (packs D x R s).Nonempty := by
    exact Exists.intro (EmptyCollection.emptyCollection : Finset V) (by simp [packs,Packed])
  apply Exists.elim (Finset.exists_mem_eq_sup _ ne Finset.card)
  intro A hA
  have eq := hA.2
  have hA := hA.1
  exact Exists.intro A (And.intro (Finset.mem_filter.mp hA).2 eq.symm)

theorem Near.packing (h : Near D E e) (x : V) (R s : Real) :
    Intrinsic.packing D x R s <= Intrinsic.packing E x (R+e) (s-e) := by
  apply Exists.elim (attained D x R s)
  intro A hA
  have eq := hA.2
  have a := hA.1
  rw [<- eq]
  apply Packed.le_packing
  constructor
  . intro y hy
    linarith only [a.1 y hy, (abs_le.mp (h x y)).1]
  . intro y hy z hz ne
    linarith only [a.2 y hy z hz ne, (abs_le.mp (h y z)).2]

/-- A maximum strict packing covers by closed balls of the same radius. -/
theorem cover_of_packing (m : MetricTable D) (x : V) (R : Real) (hs : 0 <= s) :
    exists A, Covers D x R s A /\ A.card = packing D x R s := by
  apply Exists.elim (attained D x R s)
  intro A hA
  have eq := hA.2
  have a := hA.1
  refine Exists.intro A (And.intro ?_ eq)
  intro y hy
  by_contra! miss
  have outside : Not (Membership.mem A y) := by
    intro mem
    have l := miss y mem
    rw [m.zero] at l
    exact (not_lt_of_ge hs) l
  have larger : Packed D x R s (insert y A) := by
    constructor
    . intro z hz
      rcases Finset.mem_insert.mp hz with rfl | mem
      . exact hy
      . exact a.1 z mem
    . intro z hz w hw ne
      rcases Finset.mem_insert.mp hz with rfl | memz <;>
        rcases Finset.mem_insert.mp hw with rfl | hw
      . exact (ne rfl).elim
      . rw [m.sym]
        exact miss _ hw
      . exact miss _ memz
      . exact a.2 _ memz _ hw ne
  have bad := larger.le_packing
  rw [Finset.card_insert_of_notMem outside,eq] at bad
  omega

/-- No radius-s ball can serve two points strictly more than 2s apart. -/
theorem packing_le_cover (m : MetricTable D) {x : V} (c : Covers D x R s A) :
    packing D x R (2*s) <= A.card := by
  apply Exists.elim (attained D x R (2*s))
  intro B hB
  have eq := hB.2
  have b := hB.1
  haveI : Nonempty V := Nonempty.intro x
  choose! f mem close using c
  rw [<- eq]
  apply Finset.card_le_card_of_injOn f (fun y hy => mem y (b.1 y hy))
  intro y hy z hz same
  by_contra ne
  have l := close y (b.1 y hy)
  rw [same,m.sym] at l
  linarith only [b.2 _ hy _ hz ne, l, close z (b.1 z hz), m.tri y (f z) z]

/-- Local integer doubling dimension at most k at this radius. -/
def DoublesAt (D : V -> V -> Real) (x : V) (R : Real) (k : Nat) : Prop :=
  exists A, Covers D x R (R/2) A /\ A.card <= 2^k

/-- Two tests on observations E bracket the true local doubling threshold. -/
theorem Near.doubling (h : Near D E e) (m : MetricTable D) (x : V) (hR : 0 <= R) (k : Nat) :
    (Intrinsic.packing E x (R+e) (R/2-e) <= 2^k -> DoublesAt D x R k) /\
    (DoublesAt D x R k -> Intrinsic.packing E x (R-e) (R+e) <= 2^k) := by
  constructor
  . intro upper
    apply Exists.elim (cover_of_packing m x R (show 0 <= R/2 by linarith))
    intro A hA
    have eq := hA.2
    have c := hA.1
    exact Exists.intro A (And.intro c (eq.le.trans ((h.packing x R (R/2)).trans upper)))
  . intro cert
    apply Exists.elim (cert)
    intro A hA
    have small := hA.2
    have c := hA.1
    have l := h.symm.packing x (R-e) (R+e)
    have u := packing_le_cover m c
    rw [sub_add_cancel,add_sub_cancel_right] at l
    rw [show 2*(R/2) = R by ring] at u
    exact l.trans (u.trans small)

/-- Equal positive r and s give the equilateral metric. Taking r = 2 and s = 1
gives the cycle metric, with the first bit identifying opposite pairs. -/
private def cycleCost (r s : Real) (x y : Prod Bool Bool) : Real :=
  if x = y then 0 else if x.1 = y.1 then r else s

private theorem cycleMetric {a b : Real} (ha : 1 <= a) (ua : a <= 2)
    (hb : 1 <= b) (ub : b <= 2) : MetricTable (cycleCost a b) := by
  have bound (x y : Prod Bool Bool) (ne : Ne x y) :
      1 <= cycleCost a b x y /\ cycleCost a b x y <= 2 := by
    unfold cycleCost
    rw [if_neg ne]
    split <;> constructor <;> assumption
  have zero (x) : cycleCost a b x x = 0 := by simp [cycleCost]
  have upper (x y) : cycleCost a b x y <= 2 := by
    by_cases h : x = y
    . rw [h,zero]
      norm_num
    exact (bound _ _ h).2
  constructor
  . exact zero
  . intro x y ne
    linarith only [(bound _ _ ne).1]
  . intro x y
    simp only [cycleCost, eq_comm]
  . intro x y z
    by_cases h : x = y
    . rw [h,zero,zero_add]
    by_cases g : y = z
    . rw [g,zero,add_zero]
    linarith only [upper x z, (bound _ _ h).1, (bound _ _ g).1]

/-- The factor 2 in Near.four is attained even for metric inputs.
At threshold 1 the observed cycle has edges absent from the equilateral table. -/
theorem four_sharp :
    exists D E : Prod Bool Bool -> Prod Bool Bool -> Real,
      MetricTable D /\ MetricTable E /\ Near D E (1/2) /\ FourPoint D 0 /\
      (forall t, FourPoint E t <-> 1 <= t) /\
      exists A, Rips E 1 A /\ Not (Rips D 1 A) := by
  let D := cycleCost (3/2) (3/2)
  let E := cycleCost 2 1
  have near : Near D E (1/2) := by
    intro x y
    unfold D E cycleCost
    split_ifs <;> norm_num
  have flat : FourPoint D 0 := by
    intro a b c d
    by_cases h : a = b
    . subst b
      simp [D,cycleCost,add_comm]
    by_cases j : c = d
    . subst d
      simp [D,cycleCost]
    apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    simp [D,cycleCost,h,j]
    split_ifs <;> norm_num
  refine Exists.intro D (Exists.intro E (And.intro (cycleMetric (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)) (And.intro (cycleMetric (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
      (And.intro near (And.intro flat (And.intro ?_ ?_))))))
  . intro t
    constructor
    . intro p
      have l := p (false,false) (true,false) (false,true) (true,true)
      norm_num [E,cycleCost] at l
      linarith
    . intro ht a b c d
      linarith only [near.four flat a b c d,ht]
  . refine Exists.intro ({(false,false),(true,false)} : Finset (Prod Bool Bool)) ?_
    norm_num [Rips,D,E,cycleCost,Finset.mem_insert,or_imp,forall_and]

end Observer.Intrinsic
