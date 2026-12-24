import Chances
set_option autoImplicit false
noncomputable section
namespace Parties
open Finset Dispatch

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

-- One private seat per person (left) and a pool of shared seats (right).
-- A ticket is drawn after one fixed loss. All groups of at most g
-- must have at least r successful tickets, for every possible loss.
def contract (A B : Type) [DecidableEq A] [DecidableEq B]
    {I : Type} (m : Nat) (g r : I -> Nat) : Prop :=
  exists f : Fin m -> A -> Sum A B,
    (forall j, Function.Injective (f j)) /\
    (forall j a x, f j a = Sum.inl x -> a = x) /\
    forall i (t : Finset A), t.card <= g i -> forall b,
      r i <= (univ.filter (fun j => Not (Membership.mem (t.image (f j)) b))).card

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem lost {m : Nat} (f : Fin m -> A -> B) (inj : forall j, Function.Injective (f j))
    (t : Finset A) (b : B) :
    t.sum (fun a => tally f a b) +
    (univ.filter (fun j => Not (Membership.mem (t.image (f j)) b))).card = m := by
  let p := fun j (a : t) => f j a.val
  have eq (j : Fin m) : univ.image (p j) = t.image (f j) := by
    ext x
    simp [p]
  have h := book p (fun j _ _ e => Subtype.ext (inj j e)) b
  simp_rw [eq] at h
  rw [<- sum_coe_sort t (fun a => tally f a b)]
  exact h

-- If the g highest seat counts sum to at most h, then everybody
-- outside those g has count at most floor(h/g).
omit [DecidableEq A] in
theorem column (x : A -> Nat) (g h : Nat) (pos : 0 < g) (size : g <= Fintype.card A)
    (cap : forall t : Finset A, t.card <= g -> t.sum x <= h) :
    univ.sum x <= Fintype.card A * (h/g) + h%g := by
  classical
  let high := univ.filter fun a => h/g < x a
  have few : high.card <= g := by
    by_contra bad
    have hs : g <= high.card := by omega
    cases exists_subsuperset_card_eq (empty_subset high) (show ({} : Finset A).card <= g by simp) hs; rename_i t ht
    have top : t.sum (fun _ => h/g+1) <= t.sum x := by
      apply sum_le_sum
      intro a ha
      exact (mem_filter.mp (ht.2.1 ha)).2
    rw [sum_const_nat (fun _ _ => rfl),ht.2.2] at top
    exact (Nat.lt_mul_div_succ h pos).not_ge (top.trans (cap t ht.2.2.le))
  cases exists_subsuperset_card_eq (subset_univ high) few (by simpa using size)
  rename_i t ht
  have small : (univ \ t).sum x <= (univ \ t).sum (fun _ => h/g) := by
    apply sum_le_sum
    intro a ha
    apply Nat.le_of_not_gt
    intro large
    exact (mem_sdiff.mp ha).2 (ht.1 (mem_filter.mpr (And.intro (mem_univ a) large)))
  rw [sum_const_nat (fun _ _ => rfl),card_sdiff_of_subset ht.2.1,card_univ,
      ht.2.2,Nat.sub_mul] at small
  have c := cap t ht.2.2.le
  rw [<- sum_sdiff (f := x) ht.2.1]
  refine (Nat.add_le_add small c).trans ?_
  have lim := Nat.mul_le_mul_right (h/g) size
  have div := Nat.div_add_mod h g
  omega

-- The remaining unit slots after assigning q copies to each shared pair.
theorem splitLoad (n d r m : Nat) (dp : 0 < d)
    (ok : n*r <= d*m) :
    exists q s u : Nat, d*q+s = r /\ s <= d /\ n*s <= d*u /\ n*q+u <= m := by
  let q := r/d
  let s := r%d
  have eq : d*q+s = r := Nat.div_add_mod r d
  have lt : s < d := Nat.mod_lt _ dp
  have pay : d*(n*q)+n*s = n*r := by
    rw [<- eq,Nat.mul_add,Nat.mul_left_comm n d q]
  have size : n*q <= m := Nat.le_of_mul_le_mul_left (by omega) dp
  have spare : n*s <= d*(m-n*q) := by rw [Nat.mul_sub]; omega
  exact Exists.intro q (Exists.intro s (Exists.intro (m-n*q)
    (And.intro eq (And.intro lt.le (And.intro spare (by omega))))))

theorem sameLoad (n g h q u : Nat) (gp : 0 < g) (gn : g <= n)
    (ok : n*q+u <= n*(h/g)+h%g) : g*(q+1) <= h \/ g*q+u <= h := by
  by_cases low : q < h/g
  . exact Or.inl ((Nat.mul_le_mul_left g low).trans (Nat.mul_div_le _ _))
  . have upper : q <= h/g := by
      by_contra bad
      have hyp : n*(h/g+1) <= n*q := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add,Nat.mul_one] at hyp
      have := Nat.mod_lt h gp
      omega
    have equal : q = h/g := by omega
    rw [equal] at ok
    right
    rw [equal]
    have := Nat.div_add_mod h g
    omega

-- Use every shared seat q times per traveler, then add at most
-- one use per edge. The aggregate and group limits remain distinct.
theorem packed (m r : Nat)
    (dp : 0 < Fintype.card B) (ok : Fintype.card A*r <= Fintype.card B*m) :
    exists c : A -> B -> Nat, (forall a, univ.sum (c a) = r) /\
      (forall b, univ.sum (fun a => c a b) <= m) /\
      forall g h, 0 < g -> g <= Fintype.card A ->
        m <= Fintype.card A*(h/g)+h%g ->
        forall t : Finset A, t.card <= g -> forall b, t.sum (fun a => c a b) <= h := by
  cases splitLoad _ _ r m dp ok; rename_i q no
  cases no; rename_i s more
  cases more; rename_i u details
  let menu := fun _ : A => (univ : Finset B)
  have cut (t : Finset A) :
      t.card * s <= univ.sum (fun b => min u ((Chances.need menu t b).card * 1)) := by
    have same (b : B) : Chances.need menu t b = t := by ext; simp [Chances.need,menu]
    simp_rw [same,Nat.mul_one]
    rw [sum_const_nat (fun _ _ => rfl),card_univ]
    cases le_total u t.card with
    | inl le =>
      rw [min_eq_left le]
      exact (Nat.mul_le_mul_right _ (card_le_univ t)).trans details.2.2.1
    | inr le =>
      rw [min_eq_right le,Nat.mul_comm t.card]
      exact Nat.mul_le_mul_right _ details.2.1
  cases Chances.counts menu s u 1 cut; rename_i p hp
  let c := fun a b => q + tally p a b
  have total (t : Finset A) (b : B) : t.sum (fun a => c a b) =
      t.card*q + t.sum (fun a => tally p a b) := by
    unfold c
    rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl)]
  refine Exists.intro c (And.intro ?_ (And.intro ?_ ?_))
  . intro a
    unfold c
    rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl),card_univ]
    exact (congrArg (fun t => Fintype.card B * q + t) (rows p a)).trans details.1
  . intro b
    rw [total,card_univ]
    exact (Nat.add_le_add_left (hp.2.1 b) _).trans details.2.2.2
  . intro g h gp gn cap t ht b
    cases sameLoad _ g h q u gp gn (details.2.2.2.trans cap) with
    | inl le =>
      have small : t.sum (fun a => c a b) <= t.sum (fun _ => q+1) :=
        sum_le_sum (fun a _ => Nat.add_le_add_left (hp.2.2 a b) q)
      rw [sum_const_nat (fun _ _ => rfl)] at small
      exact (small.trans (Nat.mul_le_mul_right _ ht)).trans le
    | inr le =>
      rw [total]
      exact (Nat.add_le_add (Nat.mul_le_mul_right q ht)
        ((sum_le_sum_of_subset (subset_univ t)).trans (hp.2.1 b))).trans le



variable {I : Type}

-- x is the required number of shared assignments per person.
-- L is an upper bound on the total use of any one shared seat.
def budget (n d m : Nat) (g r : I -> Nat) :=
  exists x L : Nat, x <= m /\ L <= m /\ n*x <= d*L /\
    forall i, r i <= x /\ L <= n*((m-r i)/g i) + (m-r i)%g i

theorem feasible (m : Nat) (g need : I -> Nat)
    (gp : forall i, 0 < g i) (gn : forall i, g i <= Fintype.card A)
    (dp : 0 < Fintype.card B)
    (ok : budget (Fintype.card A) (Fintype.card B) m g need) :
    contract A B m g need := by
  cases ok; rename_i r rest
  cases rest; rename_i L cond
  have hr := cond.1
  have hm := cond.2.1
  have goals := cond.2.2.2
  cases packed L r dp cond.2.2.1; rename_i c hc
  let C := fun a => Sum.elim (fun x => if a = x then m-r else 0) (c a)
  have row (a : A) : univ.sum (C a) = m := by
    rw [Fintype.sum_sum_type]
    simp [hc.1,Nat.sub_add_cancel hr]
  have priv (x : A) : univ.sum (fun a => C a (Sum.inl x)) = m-r := by
    simp [C]
  have col (b : Sum A B) : univ.sum (fun a => C a b) <= m := by
    cases b with
    | inl x => rw [priv]; omega
    | inr y => exact (hc.2.1 y).trans hm
  cases rounds m C row col; rename_i f hf
  refine Exists.intro f (And.intro hf.1 (And.intro ?_ ?_))
  . intro j a x eq
    have pos := used f j a
    rw [eq,hf.2] at pos
    by_contra bad
    simp [C,bad] at pos
  . intro i t ht b
    have ri := (goals i).1
    have bd : t.sum (fun a => C a b) <= m-need i := by
      cases b with
      | inl x => exact (sum_le_sum_of_subset (subset_univ t)).trans ((priv x).le.trans (Nat.sub_le_sub_left ri m))
      | inr y => exact hc.2.2 _ _ (gp i) (gn i) (goals i).2 t ht y
    have eq := lost f hf.1 t b
    simp_rw [hf.2] at eq
    omega

theorem necessary [Fintype I] (m : Nat) (g r : I -> Nat)
    (gp : forall i, 0 < g i) (gn : forall i, g i <= Fintype.card A)
    (hr : forall i, r i <= m) (ok : contract A B m g r) :
    budget (Fintype.card A) (Fintype.card B) m g r := by
  cases ok; rename_i f hf
  let y := fun b : B => univ.sum (fun a => tally f a (Sum.inr b))
  let L := univ.sup y
  let x := univ.sup r
  have quota (i : I) (t : Finset A) (ht : t.card <= g i) (b : Sum A B) :
      t.sum (fun a => tally f a b) <= m-r i := by
    have eq := lost f hf.1 t b
    have good := hf.2.2 i t ht b
    omega
  have hL : L <= m := by
    apply Finset.sup_le
    intro b _
    exact Nat.le_of_add_right_le (book f hf.1 (Sum.inr b)).le
  have lower (a : A) : x <= univ.sum (fun b => tally f a (Sum.inr b)) := by
    apply Finset.sup_le
    intro i _
    have only : univ.sum (fun x => tally f a (Sum.inl x)) = tally f a (Sum.inl a) := by
      refine sum_eq_single_of_mem a (mem_univ _) ?_
      intro x _ hx
      apply sum_eq_zero
      intro j _
      apply if_neg
      exact fun eq => hx (hf.2.1 j a x eq).symm
    have pay := rows f a
    rw [Fintype.sum_sum_type,only] at pay
    have bound := hf.2.2 i {a} (by simpa using gp i) (Sum.inl a)
    have eq := lost f hf.1 {a} (Sum.inl a)
    rw [sum_singleton] at eq
    omega
  have first : univ.sum (fun _ : A => x) <=
      univ.sum (fun a => univ.sum (fun b => tally f a (Sum.inr b))) :=
    sum_le_sum (fun a _ => lower a)
  rw [sum_comm,sum_const_nat (fun _ _ => rfl),card_univ] at first
  have last : univ.sum y <= univ.sum (fun _ : B => L) :=
    sum_le_sum (fun _ hb => Finset.le_sup (f := y) hb)
  rw [sum_const_nat (fun _ _ => rfl),card_univ] at last
  refine Exists.intro x (Exists.intro L (And.intro (Finset.sup_le (fun i _ => hr i))
    (And.intro hL (And.intro (first.trans last) ?_))))
  intro i
  refine And.intro (Finset.le_sup (f := r) (mem_univ i)) ?_
  apply Finset.sup_le
  intro b _
  exact column _ _ _ (gp i) (gn i) (fun t ht => quota i t ht _)

theorem profileIff [Fintype I] (m : Nat) (g r : I -> Nat)
    (gp : forall i, 0 < g i) (gn : forall i, g i <= Fintype.card A)
    (hr : forall i, r i <= m) (dp : 0 < Fintype.card B) :
    contract A B m g r <-> budget (Fintype.card A) (Fintype.card B) m g r :=
  Iff.intro (necessary _ _ _ gp gn hr) (feasible _ _ _ gp gn dp)

def protect (A B : Type) [DecidableEq A] [DecidableEq B]
    (m g r : Nat) := contract A B m (fun _ : Unit => g) (fun _ => r)

theorem partiesIff (m g r : Nat) (hr : r <= m)
    (gp : 0 < g) (gn : g <= Fintype.card A) (dp : 0 < Fintype.card B) :
    protect A B m g r <->
      Fintype.card A * r <= Fintype.card B *
        min m (Fintype.card A * ((m-r)/g) + (m-r)%g) := by
  unfold protect
  rw [profileIff _ _ _ (fun _ => gp) (fun _ => gn) (fun _ => hr) dp]
  constructor
  . intro ok
    cases ok; rename_i x rest
    cases rest; rename_i L c
    have one := c.2.2.2 ()
    exact (Nat.mul_le_mul_left _ one.1).trans
      (c.2.2.1.trans (Nat.mul_le_mul_left _ (le_min c.2.1 one.2)))
  . intro h
    exact Exists.intro r (Exists.intro (min m (Fintype.card A * ((m-r)/g) + (m-r)%g))
      (And.intro hr (And.intro (min_le_left _ _) (And.intro h
        (fun _ => And.intro (le_refl _) (min_le_right _ _))))))

theorem pairs : Not (protect (Fin 3) (Fin 2) 2 2 1) /\
    protect (Fin 3) (Fin 2) 4 2 2 /\
    Not (protect (Fin 3) (Fin 2) 6 2 3) := by
  rw [partiesIff _ _ _ (by decide) (by decide) (by decide) (by decide),
      partiesIff _ _ _ (by decide) (by decide) (by decide) (by decide),
      partiesIff _ _ _ (by decide) (by decide) (by decide) (by decide)]
  decide


-- The ratio alone misses an integer restriction. The boundary is
-- attainable in multiples of max n (d+g) tickets. For g < n <= d+g
-- these multiples are necessary even when the fraction reduces.
theorem ratio (n d g m r : Nat) (gp : 0 < g) (gn : g <= n) (hr : r <= m)
    (cut : n*r <= d * min m (n*((m-r)/g)+(m-r)%g)) :
    max n (d+g) * r <= d*m /\
      ((d+g)*r = d*m -> g < n -> 0 < d -> Dvd.dvd (d+g) m) := by
  let h := m-r
  let p := h/g
  let z := h%g
  have e : g*p+z = h := Nat.div_add_mod h g
  have e2 : h+r=m := Nat.sub_add_cancel hr
  have bound : n*r <= d*(n*p+z) :=
    cut.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have scaled : g*(n*r) <= g*(d*(n*p+z)) := Nat.mul_le_mul_left g bound
  have less : g*(d*(n*p+z)) <= n*(d*h) := by
    have tz := Nat.mul_le_mul_right z gn
    have eq := congrArg (fun x => d*(n*x)) e
    have order := Nat.mul_le_mul_left d tz
    dsimp only at eq
    linarith
  have max1 := cut.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  have plain : g*r <= d*h := by
    apply Nat.le_of_mul_le_mul_left _ (gp.trans_le gn)
    rw [Nat.mul_left_comm n g r]
    exact scaled.trans less
  have max2 : (d+g)*r <= d*m := by
    rw [<- e2,Nat.mul_add,Nat.add_mul]
    omega
  refine And.intro ?_ ?_
  . cases le_total n (d+g) with
    | inl le => rw [max_eq_right le]; exact max2
    | inr le => rw [max_eq_left le]; exact max1
  . intro tie proper dp
    have eq : g*r = d*h := by
      rw [<- e2,Nat.mul_add,Nat.add_mul] at tie
      omega
    have zero : z = 0 := by
      by_contra bad
      have strict := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right proper (Nat.pos_of_ne_zero bad)) dp
      have sx := congrArg (fun x => d*(n*x)) e
      have sy := congrArg (fun x => n*x) eq
      dsimp only at sx sy
      linarith
    have eqh : h=g*p := by omega
    have eqr : r=d*p := by
      apply Nat.eq_of_mul_eq_mul_left gp
      rw [eq,eqh,Nat.mul_left_comm d g p]
    refine Exists.intro p ?_
    rw [<- e2,eqh,eqr,Nat.add_mul,add_comm]

theorem achieve (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (g k : Nat) (gp : 0 < g) (gn : g <= Fintype.card A) (dp : 0 < Fintype.card B) :
    protect A B (max (Fintype.card A) (Fintype.card B+g) * k) g (Fintype.card B * k) := by
  let n := Fintype.card A
  let d := Fintype.card B
  let m := max n (d+g) * k
  have first : n*k <= m := Nat.mul_le_mul_right _ (le_max_left _ _)
  have second : (d+g)*k <= m := Nat.mul_le_mul_right _ (le_max_right _ _)
  rw [Nat.add_mul] at second
  have hr : d*k <= m := by omega
  have lo : k <= (m-d*k)/g := by
    rw [Nat.le_div_iff_mul_le gp,Nat.mul_comm]
    omega
  apply (partiesIff _ _ _ hr gp gn dp).mpr
  rw [Nat.mul_left_comm (Fintype.card A) (Fintype.card B) k]
  apply Nat.mul_le_mul_left
  exact le_min first ((Nat.mul_le_mul_left n lo).trans (Nat.le_add_right _ _))

-- The individual and pair specifications each hold, on different
-- lotteries. Their strongest row and strongest column conflict.
theorem incompatible :
    protect (Fin 3) (Fin 2) 12 1 8 /\
    protect (Fin 3) (Fin 2) 12 2 6 /\
    Not (contract (Fin 3) (Fin 2) 12 (fun b : Bool => if b then 2 else 1)
      (fun b => if b then 6 else 8)) := by
  rw [partiesIff _ _ _ (by decide) (by decide) (by decide) (by decide),
      partiesIff _ _ _ (by decide) (by decide) (by decide) (by decide)]
  refine And.intro (by decide) (And.intro (by decide) ?_)
  intro h
  have ok := necessary _ _ _ (by intro b; cases b <;> decide)
    (by intro b; cases b <;> decide) (by intro b; cases b <;> decide) h
  cases ok; rename_i x rest
  cases rest; rename_i L c
  have lo : 8 <= x := (c.2.2.2 false).1
  have hi : L <= 9 := (c.2.2.2 true).2
  have pay : 3*x <= 2*L := c.2.2.1
  omega

end Parties
