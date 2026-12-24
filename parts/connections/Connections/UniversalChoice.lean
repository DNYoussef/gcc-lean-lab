import Std

/-! Universal minimization on three discrete losses. -/
namespace Connections.UniversalChoice

structure Triple where
  err : Nat
  work : Nat
  size : Nat
  deriving DecidableEq

def Below (a b : Triple) : Prop :=
  a.err <= b.err /\ a.work <= b.work /\ a.size <= b.size

def Positive (p : Triple) : Prop :=
  0 < p.err /\ 0 < p.work /\ 0 < p.size

def bill (p a : Triple) : Nat :=
  p.err * a.err + p.work * a.work + p.size * a.size

/-- Price one unit above the rival's total losses on the contested axis. -/
def premium (b : Triple) := b.err + b.work + b.size + 1

theorem separate (a b : Triple) (h : Not (Below a b)) :
    Exists fun p => Positive p /\ bill p b < bill p a := by
  have step : forall x y : Nat, x < y ->
      premium b * x + premium b <= premium b * y := by
    intro x y lt
    rw [<- Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  unfold Below at h
  by_cases e : b.err < a.err
  . refine Exists.intro (Triple.mk (premium b) 1 1) ?_
    have bound := step _ _ e
    simp only [Positive, bill, Nat.one_mul]
    unfold premium at *
    omega
  by_cases w : b.work < a.work
  . refine Exists.intro (Triple.mk 1 (premium b) 1) ?_
    have bound := step _ _ w
    simp only [Positive, bill, Nat.one_mul]
    unfold premium at *
    omega
  have s : b.size < a.size := by omega
  refine Exists.intro (Triple.mk 1 1 (premium b)) ?_
  have bound := step _ _ s
  simp only [Positive, bill, Nat.one_mul]
  unfold premium at *
  omega

theorem monotone {a b : Triple} (h : Below a b) (p : Triple) :
    bill p a <= bill p b :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h.1)
    (Nat.mul_le_mul_left _ h.2.1)) (Nat.mul_le_mul_left _ h.2.2)

variable {X : Type} (menu : List X) (loss : X -> Triple) (x : X)

/-- Weak winners include all identities with the same best triple. -/
theorem universal :
    (Membership.mem menu x /\ forall p, Positive p ->
      forall y, Membership.mem menu y -> bill p (loss x) <= bill p (loss y)) <->
    (Membership.mem menu x /\ forall y, Membership.mem menu y -> Below (loss x) (loss y)) := by
  constructor
  . intro h
    refine And.intro h.1 ?_
    intro y hy
    apply Classical.byContradiction
    intro bad
    exact (separate _ _ bad).elim fun p hp => Nat.not_lt_of_ge (h.2 p hp.1 y hy) hp.2
  . intro h
    exact And.intro h.1 (fun p _ y hy => monotone (h.2 y hy) p)

/-- Under strictly positive prices, equality above a least triple forces a copy. -/
theorem tied {a b p : Triple} (h : Below a b) (hp : Positive p)
    (eq : bill p a = bill p b) : a = b := by
  have e := Nat.mul_le_mul_left p.err h.1
  have w := Nat.mul_le_mul_left p.work h.2.1
  have s := Nat.mul_le_mul_left p.size h.2.2
  unfold bill at eq
  have he : a.err = b.err := Nat.eq_of_mul_eq_mul_left hp.1 (by omega)
  have hw : a.work = b.work := Nat.eq_of_mul_eq_mul_left hp.2.1 (by omega)
  have hs : a.size = b.size := Nat.eq_of_mul_eq_mul_left hp.2.2 (by omega)
  cases a
  cases b
  simp_all

/-- A unique universal winner also needs a unique identity at that triple. -/
theorem uniqueUniversal :
    (Membership.mem menu x /\ forall p, Positive p ->
      forall y, Membership.mem menu y -> (Not (y = x)) -> bill p (loss x) < bill p (loss y)) <->
    (Membership.mem menu x /\ forall y, Membership.mem menu y ->
      Below (loss x) (loss y) /\ (loss x = loss y -> y = x)) := by
  constructor
  . intro h
    have least := (universal menu loss x).mp (And.intro h.1 (by
      intro p hp y hy
      by_cases eq : y = x
      . subst y
        exact Nat.le_refl _
      exact Nat.le_of_lt (h.2 p hp y hy eq)))
    refine And.intro h.1 ?_
    intro y hy
    refine And.intro (least.2 y hy) ?_
    intro same
    apply Classical.byContradiction
    intro ne
    have lt := h.2 (Triple.mk 1 1 1) (by unfold Positive; decide) y hy ne
    rw [same] at lt
    exact Nat.lt_irrefl _ lt
  . intro h
    refine And.intro h.1 ?_
    intro p hp y hy ne
    have pair := h.2 y hy
    exact Nat.lt_of_le_of_ne (monotone pair.1 p) (fun eq => ne (pair.2 (tied pair.1 hp eq)))

/-- Saving three work units in exchange for two error units. -/
theorem switch (p : Triple) :
    bill p (Triple.mk 1 5 2) <= bill p (Triple.mk 3 2 2) <->
      3 * p.work <= 2 * p.err := by
  simp only [bill]
  omega

end Connections.UniversalChoice
