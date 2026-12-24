import Dispatch
set_option autoImplicit false
noncomputable section
namespace Chances
open Finset Dispatch

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def need (menu : A -> Finset B) (t : Finset A) (b : B) :=
  t.filter (fun a => Membership.mem (menu a) b)

-- A port is a distinct copy of a passenger and seat pair.
abbrev Port (A B : Type) (v : Nat) := Prod B (Prod A (Fin v))
abbrev Request (A B : Type) (m d : Nat) :=
  Sum (Prod A (Fin m)) (Prod B (Fin d))

def ports (menu : A -> Finset B) (m d v : Nat) :
    Request A B m d -> Finset (Port A B v)
  | Sum.inl z => univ.filter fun w => w.2.1 = z.1 /\ Membership.mem (menu z.1) w.1
  | Sum.inr z => univ.filter fun w => w.1 = z.1

def realPart {P Q : Type} [Fintype P] [DecidableEq P] [DecidableEq Q]
    (s : Finset (Sum P Q)) := univ.filter fun x => Membership.mem s (Sum.inl x)

def reservePart {P Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq P]
    (s : Finset (Sum P Q)) := univ.filter fun x => Membership.mem s (Sum.inr x)

theorem splitCount {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (s : Finset (Sum P Q)) :
    s.card = (realPart s).card + (reservePart s).card := by
  unfold realPart reservePart
  rw [card_filter, card_filter, <- Fintype.sum_sum_type (fun z => if Membership.mem s z then (1 : Nat) else 0)]
  simp

def over {P Q : Type} [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (s : Finset (Prod P Q)) (p : P) :=
  univ.filter fun q => Membership.mem s (p,q)

theorem sumOver {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (s : Finset (Prod P Q)) :
    univ.sum (fun p => (over s p).card) = s.card := by
  unfold over
  simp_rw [card_filter]
  rw [<- sum_product']
  simp

-- Seat b has at most u uses in total, including at most v by any one traveler.
-- Give every traveler v ports at each seat. Reserve all but u ports at each
-- seat for dummy requests. Hall then counts both limits in a single matching.
theorem selectPorts (menu : A -> Finset B) (m u v : Nat)
    (cut : forall t : Finset A, t.card * m <= univ.sum
      (fun b => min u ((need menu t b).card * v))) :
    let d := Fintype.card A * v - u
    exists f : Request A B m d -> Port A B v, Function.Injective f /\
      forall x, Membership.mem (ports menu m d v x) (f x) := by
  intro d
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro s
  let t := (realPart s).image Prod.fst
  let y := s.biUnion (ports menu m d v)
  have localCount (b : B) :
      min u ((need menu t b).card * v) + (over (reservePart s) b).card <=
        (over y b).card := by
    by_cases h : (over (reservePart s) b).Nonempty
    . have all : (over y b) = univ := by
        apply eq_univ_of_forall
        intro w
        cases h; rename_i j hj
        have inside := (mem_filter.mp (mem_filter.mp hj).2).2
        apply mem_filter.mpr
        exact And.intro (mem_univ w) (mem_biUnion.mpr
          (Exists.intro (Sum.inr (b,j)) (And.intro inside
            (mem_filter.mpr (And.intro (mem_univ _) rfl)))))
      rw [all,card_univ,Fintype.card_prod,Fintype.card_fin]
      have bd := card_le_univ (over (reservePart s) b)
      rw [Fintype.card_fin] at bd
      have ub := Nat.mul_le_mul_right v (card_le_univ (need menu t b))
      dsimp only [d] at bd
      omega
    . rw [not_nonempty_iff_eq_empty.mp h,card_empty,add_zero]
      apply (min_le_right _ _).trans
      have incl : (need menu t b).product (univ : Finset (Fin v)) <= over y b := by
        intro q hq
        cases q; rename_i a z
        have hx := mem_filter.mp (mem_product.mp hq).1
        cases mem_image.mp hx.1; rename_i pair hp
        have mem := (mem_filter.mp hp.1).2
        have eq : pair.1 = a := hp.2
        subst a
        exact mem_filter.mpr (And.intro (mem_univ _) (mem_biUnion.mpr
          (Exists.intro (Sum.inl pair) (And.intro mem
            (mem_filter.mpr (And.intro (mem_univ _) (And.intro rfl hx.2)))))))
      have le := card_le_card incl
      simpa using le
  have inside : realPart s <= t.product (univ : Finset (Fin m)) := by
    intro p hp
    exact mem_product.mpr (And.intro (mem_image_of_mem _ hp) (mem_univ _))
  have bd := card_le_card inside
  rw [show (t.product (univ : Finset (Fin m))).card = t.card * m by simp] at bd
  have le := sum_le_sum (s := univ) (fun b _ => localCount b)
  rw [sum_add_distrib, sumOver, sumOver] at le
  rw [splitCount s]
  exact (Nat.add_le_add_right (bd.trans (cut t)) _).trans le

def Quotas (menu : A -> Finset B) (m u v : Nat) : Prop :=
  exists plan : Fin m -> A -> B,
    (forall j, Function.Injective (plan j)) /\
    (forall j a, Membership.mem (menu a) (plan j a)) /\
    (forall b, univ.sum (fun a => tally plan a b) <= u) /\
    forall a b, tally plan a b <= v

-- Raw use counts can be allocated before we choose actual ticket numbers.
theorem counts (menu : A -> Finset B) (m u v : Nat)
    (cut : forall t : Finset A, t.card * m <= univ.sum
      (fun b => min u ((need menu t b).card * v))) :
    exists p : Fin m -> A -> B, (forall i a, Membership.mem (menu a) (p i a)) /\
    (forall b, univ.sum (fun a => tally p a b) <= u) /\
    forall a b, tally p a b <= v := by
  let d := Fintype.card A * v - u
  cases selectPorts menu m u v cut; rename_i f hf
  let p := fun i a => (f (Sum.inl (a,i))).1
  have point (i : Fin m) (a : A) :
      (f (Sum.inl (a,i))).2.1 = a /\ Membership.mem (menu a) (p i a) :=
    (mem_filter.mp (hf.2 (Sum.inl (a,i)))).2
  have edge (a : A) (b : B) : tally p a b <= v := by
    let S := univ.filter (fun j : Fin m => p j a = b)
    have count : S.card <= (univ : Finset (Fin v)).card := by
      apply card_le_card_of_injOn (fun j => (f (Sum.inl (a,j))).2.2)
      . intro i _; exact mem_univ (f (Sum.inl (a,i))).2.2
      . intro i hi j hj e
        change Membership.mem S i at hi
        change Membership.mem S j at hj
        have pair : f (Sum.inl (a,i)) = f (Sum.inl (a,j)) :=
          Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
            (Prod.ext ((point i a).1.trans (point j a).1.symm) e)
        exact congrArg Prod.snd (Sum.inl.inj (hf.1 pair))
    unfold S at count
    rw [card_filter,card_univ,Fintype.card_fin] at count
    exact count
  have capacity (b : B) : univ.sum (fun a => tally p a b) <= u := by
    let F := univ.filter (fun z => (f z).1 = b)
    have count : F.card <= (univ : Finset (Prod A (Fin v))).card := by
      apply card_le_card_of_injOn (fun z => (f z).2)
      . intro x _; exact mem_univ (f x).2
      . intro i hi j hj e
        change Membership.mem F i at hi
        change Membership.mem F j at hj
        exact hf.1 (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) e)
    have dummy : d <= (reservePart F).card := by
      have count : (univ : Finset (Fin d)).card <= (reservePart F).card := by
        apply card_le_card_of_injOn (fun i => (b,i))
        . intro i _
          have eq : (f (Sum.inr (b,i))).1 = b :=
            (mem_filter.mp (hf.2 (Sum.inr (b,i)))).2
          exact mem_filter.mpr (And.intro (mem_univ _) (mem_filter.mpr
            (And.intro (mem_univ _) eq)))
        . intro i _ j _ e
          exact congrArg Prod.snd e
      simpa using count
    have tallyEq : (realPart F).card = univ.sum (fun a => tally p a b) := by
      have e : realPart F =
          univ.filter (fun x : Prod A (Fin m) => p x.2 x.1 = b) := by
        ext x; simp [F, p, realPart]
      rw [e,card_filter,Fintype.sum_prod_type]
      rfl
    rw [splitCount, tallyEq, card_univ, Fintype.card_prod, Fintype.card_fin] at count
    change Fintype.card A * v - u <= _ at dummy
    omega
  exact Exists.intro p (And.intro (fun i a => (point i a).2) (And.intro capacity edge))

theorem realize (menu : A -> Finset B) (m u v : Nat) (hu : u <= m)
    (cut : forall t : Finset A, t.card * m <= univ.sum
      (fun b => min u ((need menu t b).card * v))) :
    Quotas menu m u v := by
  cases counts menu m u v cut; rename_i p hp
  have point := hp.1
  have capacity := hp.2.1
  have edge := hp.2.2
  cases rounds m (tally p) (rows p) (fun b => (capacity b).trans hu); rename_i g hg
  refine Exists.intro g (And.intro hg.1 (And.intro ?_ (And.intro ?_ ?_)))
  . intro j a
    have pos := used g j a
    rw [hg.2] at pos
    by_contra bad
    have eq : tally p a (g j a) = 0 := by
      apply sum_eq_zero
      intro i _
      apply if_neg; intro eq
      have mem := point i a
      rw [eq] at mem
      exact bad mem
    omega
  . intro b; simp_rw [hg.2]; exact capacity b
  . intro a b; rw [hg.2]; exact edge a b

theorem quotaIff (menu : A -> Finset B) (m u v : Nat) (hu : u <= m) :
    Quotas menu m u v <-> forall t : Finset A, t.card * m <= univ.sum
      (fun b => min u ((need menu t b).card * v)) := by
  refine Iff.intro ?_ (realize menu m u v hu)
  intro existsPlan t
  cases existsPlan; rename_i f hf
  rw [<- sum_const_nat (s := t) (f := fun a => univ.sum (tally f a))
    (fun a _ => rows f a),sum_comm]
  apply sum_le_sum
  intro b _
  refine le_min ((sum_le_sum_of_subset (subset_univ t)).trans (hf.2.2.1 b)) ?_
  have equal : (need menu t b).sum (fun a => tally f a b) =
      t.sum (fun a => tally f a b) := by
    apply sum_subset (filter_subset _ t)
    intro a h bad
    apply sum_eq_zero
    intro j _
    apply if_neg; intro e
    have ok := hf.2.1 j a
    rw [e] at ok
    exact bad (mem_filter.mpr (And.intro h ok))
  rw [<- equal]
  have total : (need menu t b).sum (fun _ => v) = (need menu t b).card * v :=
    sum_const_nat (fun _ _ => rfl)
  rw [<- total]
  exact sum_le_sum (fun a _ => hf.2.2.2 a b)

-- Draw one of m named plans uniformly. The failed seat is fixed before
-- the draw. For each seat failure, each individual must succeed on at
-- least i tickets and the entire party on at least g tickets.
def blind (menu : A -> Finset B) (m i g : Nat) :=
  exists plan : Fin m -> A -> B,
    (forall j, Function.Injective (plan j)) /\
    (forall j a, Membership.mem (menu a) (plan j a)) /\
    (forall b, g <= (univ.filter (fun j =>
      Not (Membership.mem (univ.image (plan j)) b))).card) /\
    forall a b, i <= (univ.filter (fun j => Not (plan j a = b))).card

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem chances {m : Nat} (f : Fin m -> A -> B) (a : A) (b : B) :
    tally f a b + (univ.filter (fun j => Not (f j a = b))).card = m := by
  unfold tally
  rw [card_filter, <- sum_add_distrib]
  have one (j : Fin m) :
      (if f j a = b then 1 else 0) + (if Not (f j a = b) then 1 else 0) = 1 := by
    by_cases h : f j a = b <;> simp [h]
  simp_rw [one]
  simp

theorem lotteryIff (menu : A -> Finset B) (m i g : Nat)
    (hi : i <= m) (hg : g <= m) :
    blind menu m i g <-> forall t : Finset A, t.card * m <= univ.sum
      (fun b => min (m-g) ((need menu t b).card * (m-i))) := by
  rw [<- quotaIff menu m (m-g) (m-i) (Nat.sub_le _ _)]
  constructor
  . intro h; cases h; rename_i f hf
    refine Exists.intro f (And.intro hf.1 (And.intro hf.2.1 (And.intro ?_ ?_)))
    . intro b
      have e := book f hf.1 b
      have bnd := hf.2.2.1 b
      omega
    . intro a b
      have e := chances f a b
      have bnd := hf.2.2.2 a b
      omega
  . intro h; cases h; rename_i f hf
    refine Exists.intro f (And.intro hf.1 (And.intro hf.2.1 (And.intro ?_ ?_)))
    . intro b
      have e := book f hf.1 b
      have bnd := hf.2.2.1 b
      omega
    . intro a b
      have e := chances f a b
      have bnd := hf.2.2.2 a b
      omega

def backupMenu (a : A) : Finset (Option A) := {none, some a}

theorem backupTotal (t : Finset A) (u v : Nat) :
    univ.sum (fun b => min u ((need backupMenu t b).card * v)) =
      min u (t.card * v) + t.card * min u v := by
  rw [Fintype.sum_option]
  have spare : need backupMenu t none = t := by ext; simp [backupMenu,need]
  have priv (a : A) : need backupMenu t (some a) = if Membership.mem t a then {a} else ({} : Finset A) := by
    ext x
    by_cases h : Membership.mem t a
    all_goals simp [need,backupMenu,h]; aesop
  rw [spare]
  simp_rw [priv]
  have eq (a : A) :
      min u ((if Membership.mem t a then ({a} : Finset A) else {}).card * v) =
        if Membership.mem t a then min u v else 0 := by
    by_cases h : Membership.mem t a <;> simp [h]
  simp_rw [eq]
  rw [<- sum_filter]
  simp

-- Everyone has one dedicated seat plus the same spare.
theorem backupIff (m i g : Nat) (hi : i <= m) (hg : g <= m)
    (size : 2 <= Fintype.card A) :
    blind (backupMenu (A := A)) m i g <->
    Fintype.card A * max i g + g <= m := by
  rw [lotteryIff _ _ _ _ hi hg]
  have split (r : Nat) : r * m = r * min (m-g) (m-i) + r * max i g := by
    rw [<- Nat.mul_add]
    congr 1; omega
  constructor
  . intro h
    have b := h univ
    rw [backupTotal,card_univ] at b
    have e := split (Fintype.card A)
    omega
  . intro h t
    rw [backupTotal]
    have localBound : t.card * max i g <= Fintype.card A * max i g :=
      Nat.mul_le_mul_right _ (card_le_univ t)
    have two := (Nat.mul_le_mul_right (max i g) size).trans (Nat.le_of_add_right_le h)
    have du : max i g <= m-i := by omega
    have last := Nat.mul_le_mul_left t.card du
    have e := split t.card
    omega

-- A fixed six-ticket example. The group cannot be protected once on a
-- lottery which guarantees each traveler three successes after each loss.
theorem twoTravelers :
    blind (backupMenu (A := Fin 2)) 6 3 0 /\
    Not (blind (backupMenu (A := Fin 2)) 6 3 1) /\
    blind (backupMenu (A := Fin 2)) 6 2 2 := by
  rw [backupIff _ _ _ (by decide) (by decide) (by decide),
    backupIff _ _ _ (by decide) (by decide) (by decide),
    backupIff _ _ _ (by decide) (by decide) (by decide)]
  decide

end Chances
