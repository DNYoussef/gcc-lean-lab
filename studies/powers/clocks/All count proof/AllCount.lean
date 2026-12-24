import Pruning

open Tradeoffs
namespace AllCount
variable {A : Type}

structure Bill (A : Type) where
  setup : A -> Nat
  rate : A -> Nat
  size : A -> Nat
  positive : forall a, 0 < rate a

abbrev Key (A : Type) := Prod A Nat
def legal (x : Key A) := 0 < x.2
def work (b : Bill A) (x : Key A) := b.setup x.1 + b.rate x.1 * x.2
def price (b : Bill A) (p : Nat) (x : Key A) := work b x + p * b.size x.1
def prefixOf (last : A -> Nat) (x : Key A) := legal x /\ x.2 <= last x.1

theorem rising (b : Bill A) (p : Nat) (a : A) {m n : Nat} (h : m < n) :
    price b p (a,m) < price b p (a,n) := by
  exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h
    (b.positive a)) (b.setup a)) _

-- Each chart has a tested pass or a tested passing incumbent strictly
-- beating its first omitted count. The incumbent may vary by chart.
def Closed (b : Bill A) (p : Nat) (last : A -> Nat) (ok : Key A -> Prop) :=
  forall a, (exists n, prefixOf last (a,n) /\ ok (a,n)) \/
    (exists w, prefixOf last w /\ ok w /\ price b p w < price b p (a,last a + 1))

theorem winners {b : Bill A} {p : Nat} {last : A -> Nat} {ok : Key A -> Prop}
    (done : Closed b p last ok) (x : Key A) :
    Pruning.Best (prefixOf last) ok (price b p) x <->
    Pruning.Best legal ok (price b p) x := by
  apply Pruning.registered (fun _ h => h.1)
  intro y hy _ out
  have beyond : last y.1 < y.2 :=
    Nat.lt_of_not_ge (fun h => out (And.intro hy h))
  cases done y.1 with
  | inl pass =>
    apply Exists.elim pass
    intro n hn
    exact Exists.intro (y.1,n) (And.intro hn.1 (And.intro hn.2
      (rising b p y.1 (Nat.lt_of_le_of_lt hn.1.2 beyond))))
  | inr stop =>
    apply Exists.elim stop
    intro w hw
    refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1 ?_))
    have h : last y.1 + 1 <= y.2 := beyond
    cases Nat.eq_or_lt_of_le h with
    | inl eq =>
      have same : (y.1,last y.1 + 1) = y := Prod.ext rfl eq
      have hlt := hw.2.2; rw [same] at hlt; exact hlt
    | inr lt => exact Nat.lt_trans hw.2.2 (rising b p y.1 lt)

variable {C : Type} [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]

-- Coordinates are work, error and size. Distinct equal triples must fail.
theorem box {X : Type} (valid : X -> Prop) (r : X -> Scores C) (x : X) :
    Strong valid r x <->
    valid x /\ forall y, valid y -> Not (y = x) ->
      r y 0 <= r x 0 -> r y 2 <= r x 2 -> r x 1 < r y 1 := by
  constructor
  next =>
    intro win
    refine And.intro win.1 ?_
    intro y hy ne w s
    apply Exists.elim (win.2 y hy ne)
    intro i hi
    have h : i = 0 \/ i = 1 \/ i = 2 := by omega
    rcases h with h | h | h
    next => rw [h] at hi; exact False.elim (Std.not_lt_of_ge w hi)
    next => rw [h] at hi; exact hi
    next => rw [h] at hi; exact False.elim (Std.not_lt_of_ge s hi)
  next =>
    intro test
    refine And.intro test.1 ?_
    intro y hy ne
    by_cases w : r y 0 <= r x 0
    next =>
      by_cases s : r y 2 <= r x 2
      next => exact Exists.intro 1 (test.2 y hy ne w s)
      next => exact Exists.intro 2 (Std.not_le.mp s)
    next => exact Exists.intro 0 (Std.not_le.mp w)

-- Bridge ordered score representations to exact integer resource comparisons.
theorem bounded (b : Bill A) (valid : Key A -> Prop) (r : Key A -> Scores C)
    (pos : forall x, valid x -> legal x)
    (W : forall x y, r y 0 <= r x 0 <-> work b y <= work b x)
    (S : forall x y, r y 2 <= r x 2 <-> b.size y.1 <= b.size x.1)
    (x : Key A) :
    Strong valid r x <->
    valid x /\ forall a n, 0 < n -> n <= work b x ->
      work b (a,n) <= work b x -> b.size a <= b.size x.1 ->
      valid (a,n) -> Not ((a,n) = x) -> r x 1 < r (a,n) 1 := by
  rw [box]
  constructor
  next =>
    intro test
    refine And.intro test.1 ?_
    intro a n _ _ hw hs hy ne
    exact test.2 (a,n) hy ne ((W _ _).mpr hw) ((S _ _).mpr hs)
  next =>
    intro test
    refine And.intro test.1 ?_
    intro y hy ne w s
    have hw := (W x y).mp w
    have le : y.2 <= work b y := by
      have h := Nat.mul_le_mul_right y.2 (show 1 <= b.rate y.1 from b.positive _)
      rw [Nat.one_mul] at h
      exact Nat.le_trans h (Nat.le_add_left _ _)
    exact test.2 y.1 y.2 (pos y hy) (Nat.le_trans le hw) hw ((S x y).mp s) hy ne

#print axioms rising
#print axioms winners
#print axioms box
#print axioms bounded
end AllCount
