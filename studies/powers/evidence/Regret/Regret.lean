import Std
namespace Regret
variable {X : Type}

structure Bills (X : Type) where
  ok : X -> Prop
  a : X -> Nat
  b : X -> Nat
  m : Nat
  n : Nat
  pm : 0 < m
  pn : 0 < n
  lower : forall x, ok x -> m <= a x /\ n <= b x
  first : exists x, ok x /\ a x = m
  second : exists x, ok x /\ b x = n

variable (c : Bills X)

def score (x : X) := max (c.a x * c.n) (c.b x * c.m)

-- Both ratios are at most p/d, with d positive at each use.
def Within (x : X) (p d : Nat) :=
  c.a x * d <= p * c.m /\ c.b x * d <= p * c.n

private theorem scale (a m n p d : Nat) (hn : 0 < n) :
    a * d <= p * m <-> a * n * d <= p * (m * n) := by
  rw [Nat.mul_right_comm a n d, Nat.mul_assoc p m n |>.symm]
  exact Iff.intro (Nat.mul_le_mul_right n) (fun h => Nat.le_of_mul_le_mul_right h hn)

theorem threshold (x : X) (p d : Nat) (_hd : 0 < d) :
    Within c x p d <-> score c x * d <= p * (c.m * c.n) := by
  unfold Within score
  rw [scale _ _ _ _ _ c.pn, scale (c.b x) c.n c.m p d c.pm, Nat.mul_comm c.n c.m]
  constructor
  . intro h
    cases Nat.le_total (c.a x * c.n) (c.b x * c.m) with
    | inl le => rw [Nat.max_eq_right le]; exact h.2
    | inr le => rw [Nat.max_eq_left le]; exact h.1
  . intro h
    exact And.intro (Nat.le_trans (Nat.mul_le_mul_right d (Nat.le_max_left _ _)) h)
      (Nat.le_trans (Nat.mul_le_mul_right d (Nat.le_max_right _ _)) h)

-- Minimize the worst ratio by matching every bound met by any passing key.
def Best (x : X) := c.ok x /\ forall y, c.ok y ->
  forall p d, 0 < d -> Within c y p d -> Within c x p d

theorem minimax (x : X) :
    Best c x <-> c.ok x /\ forall y, c.ok y -> score c x <= score c y := by
  constructor
  . intro h
    refine And.intro h.1 ?_
    intro y hy
    have pos := Nat.mul_pos c.pm c.pn
    have w := (threshold c y (score c y) _ pos).mpr (Nat.le_refl _)
    exact Nat.le_of_mul_le_mul_right
      ((threshold c x _ _ pos).mp (h.2 y hy _ _ pos w)) pos
  . intro h
    refine And.intro h.1 ?_
    intro y hy p d hd w
    exact (threshold c x p d hd).mpr (Nat.le_trans
      (Nat.mul_le_mul_right d (h.2 y hy)) ((threshold c y p d hd).mp w))

private theorem descend (x : X) (hx : c.ok x) : exists y, Best c y := by
  classical
  by_cases less : exists z, c.ok z /\ score c z < score c x
  . cases less with
    | intro z hz => exact descend z hz.1
  . refine Exists.intro x ((minimax c x).mpr (And.intro hx ?_))
    intro y hy
    exact Nat.le_of_not_lt (fun lt => less (Exists.intro y (And.intro hy lt)))
termination_by score c x
decreasing_by exact hz.2

theorem attained : exists x, Best c x := by
  cases c.first with
  | intro x hx => exact descend c x hx.1

theorem floorScore (x : X) (hx : c.ok x) : c.m * c.n <= score c x :=
  Nat.le_trans (Nat.mul_le_mul_right c.n (c.lower x hx).1) (Nat.le_max_left _ _)

theorem unitIff (x : X) (hx : c.ok x) :
    score c x = c.m * c.n <-> c.a x = c.m /\ c.b x = c.n := by
  constructor
  . intro h
    have w := (threshold c x 1 1 (by decide)).mpr (by simp [h])
    unfold Within at w
    simp only [Nat.mul_one, Nat.one_mul] at w
    exact And.intro (Nat.le_antisymm w.1 (c.lower x hx).1)
      (Nat.le_antisymm w.2 (c.lower x hx).2)
  . intro h
    simp [score, h.1, h.2, Nat.mul_comm c.n c.m]

theorem commonIff :
    (exists x, Best c x /\ score c x = c.m * c.n) <->
    (exists x, c.ok x /\ c.a x = c.m /\ c.b x = c.n) := by
  constructor
  . intro h
    apply Exists.elim h
    intro x hx
    exact Exists.intro x (And.intro hx.1.1 ((unitIff c x hx.1.1).mp hx.2))
  . intro h
    apply Exists.elim h
    intro x hx
    have eq := (unitIff c x hx.1).mpr hx.2
    refine Exists.intro x (And.intro ((minimax c x).mpr (And.intro hx.1 ?_)) eq)
    intro y hy
    rw [eq]
    exact floorScore c y hy

-- First bill counts work alone here. Size and error are constant.
def demo : Bills (Fin 3) where
  ok := fun _ => True
  a := fun x => 2 + x.val
  b := fun x => 8 - 2 * x.val
  m := 2
  n := 4
  pm := by decide
  pn := by decide
  lower := by decide
  first := Exists.intro 0 (And.intro trivial rfl)
  second := Exists.intro 2 (And.intro trivial rfl)

theorem compromise :
    Best demo 1 /\ demo.m < demo.a 1 /\ demo.n < demo.b 1 /\
    (forall y, Ne y 1 -> score demo 1 < score demo y) /\
    Not (forall y, Ne y 1 -> demo.a 1 < demo.a y \/ (0 : Nat) < 0 \/ (0 : Nat) < 0) := by
  refine And.intro ((minimax demo 1).mpr (And.intro trivial ?_)) ?_
  . change forall y : Fin 3, True -> score demo 1 <= score demo y
    decide
  . decide

#print axioms threshold
#print axioms minimax
#print axioms attained
#print axioms floorScore
#print axioms unitIff
#print axioms commonIff
#print axioms compromise
end Regret
