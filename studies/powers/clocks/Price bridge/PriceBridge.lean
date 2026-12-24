import CapsPrices

namespace PriceBridge
noncomputable section
variable {A : Type} (legal : A -> Prop) (work err size : A -> Real)

def raw (x : A) (i : Fin 3) : Real :=
  if i = 0 then work x else if i = 1 then err x else size x

def pass (cap : Real) (x : A) : Prop := legal x /\ err x <= cap

theorem noWorseIff (x y : A) :
    Tradeoffs.NoWorse (raw work err size y) (raw work err size x) <->
    work y <= work x /\ err y <= err x /\ size y <= size x := by
  constructor
  case mp => intro h; exact And.intro (h 0) (And.intro (h 1) (h 2))
  case mpr =>
    intro h i
    by_cases w : i = 0
    next => simpa only [raw, if_pos w] using h.1
    next =>
      by_cases e : i = 1
      next => simpa only [raw, if_neg w, if_pos e] using h.2.1
      next => simpa only [raw, if_neg w, if_neg e] using h.2.2

-- Every legal setting is compared. Passing is downward closed in raw error.
theorem obstructionIff (x : A) (cap p : Real) (hp : 0 < p)
    (opt : CapsPrices.PricedBest (pass legal err cap) work size p x) :
    Not (Tradeoffs.Strong legal (raw work err size) x) <->
    exists y, Ne y x /\ CapsPrices.PricedBest (pass legal err cap) work size p y /\
      work y = work x /\ size y = size x /\
      CapsPrices.bill work size p y = CapsPrices.bill work size p x /\ err y <= err x := by
  classical
  constructor
  case mp =>
    intro fails
    by_contra absent
    apply fails
    refine And.intro opt.1.1 ?_
    intro y hy ne
    by_contra loss
    have scores := (noWorseIff work err size x y).mp (Tradeoffs.noLoss.mp loss)
    have wy := scores.1
    have ey := scores.2.1
    have sy := scores.2.2
    have passY : pass legal err cap y := And.intro hy (le_trans ey opt.1.2)
    have payment := opt.2 y passY
    unfold CapsPrices.bill at payment
    have sw := mul_le_mul_of_nonneg_left sy hp.le
    have weq : work y = work x := le_antisymm wy (by linarith only [payment, sw])
    have seq : size y = size x := by
      apply le_antisymm sy
      apply (mul_le_mul_iff_of_pos_left hp).mp
      linarith only [payment, wy]
    have tie : CapsPrices.bill work size p y = CapsPrices.bill work size p x := by
      unfold CapsPrices.bill
      rw [weq, seq]
    have optY : CapsPrices.PricedBest (pass legal err cap) work size p y :=
      And.intro passY (fun z hz => tie.le.trans (opt.2 z hz))
    exact absent (Exists.intro y (And.intro ne (And.intro optY
      (And.intro weq (And.intro seq (And.intro tie ey))))))
  case mpr =>
    intro witness strong
    let y := Classical.choose witness
    have hw := Classical.choose_spec witness
    let ne := hw.1
    let optY := hw.2.1
    let weq := hw.2.2.1
    let seq := hw.2.2.2.1
    let ey := hw.2.2.2.2.2
    exact Tradeoffs.noLoss.mpr ((noWorseIff work err size x y).mpr
      (And.intro weq.le (And.intro ey seq.le))) (strong.2 y optY.1.1 ne)

theorem uniqueStrong (x : A) (cap p : Real) (hp : 0 < p)
    (opt : CapsPrices.PricedBest (pass legal err cap) work size p x)
    (unique : forall y, CapsPrices.PricedBest (pass legal err cap) work size p y -> y = x) :
    Tradeoffs.Strong legal (raw work err size) x := by
  by_contra failure
  have witness := (obstructionIff legal work err size x cap p hp opt).mp failure
  have hw := Classical.choose_spec witness
  exact hw.1 (unique (Classical.choose witness) hw.2.1)

def allLegal (_ : Bool) : Prop := True
def zero (_ : Bool) : Real := 0
def zeroSize (b : Bool) : Real := if b then 0 else 1
def crossWork (b : Bool) : Real := if b then 1 else 0

-- Dropping the strictly positive size price hides a strict size improvement.
def zeroClaim := Tradeoffs.Strong allLegal (raw zero zero zeroSize) false

theorem zeroBest : CapsPrices.PricedBest (pass allLegal zero 1) zero zeroSize 0 false := by
  constructor
  next => exact And.intro trivial (by norm_num [zero])
  next => intro y _; simp [CapsPrices.bill, zero]

theorem zeroRefuted : Not zeroClaim := by
  intro strong
  have nw := (noWorseIff zero zero zeroSize false true).mpr (by norm_num [zero, zeroSize])
  exact Tradeoffs.noLoss.mpr nw (strong.2 true trivial (by decide))

-- At positive price, a bill tie can be a strict work-size tradeoff.
def tieClaim := Not (Tradeoffs.Strong allLegal (raw crossWork zero zeroSize) false)

theorem tieBest (b : Bool) :
    CapsPrices.PricedBest (pass allLegal zero 1) crossWork zeroSize 1 b := by
  constructor
  next => exact And.intro trivial (by norm_num [zero])
  next => intro y _; cases b <;> cases y <;> norm_num [CapsPrices.bill, crossWork, zeroSize]

theorem tieStrong (b : Bool) : Tradeoffs.Strong allLegal (raw crossWork zero zeroSize) b := by
  refine And.intro trivial ?_
  intro y _ ne
  cases b <;> cases y
  next => exact False.elim (ne rfl)
  next => exact Exists.intro 0 (by norm_num [raw, crossWork])
  next => exact Exists.intro 2 (show (0:Real) < 1 by norm_num)
  next => exact False.elim (ne rfl)

theorem tieRefuted : Not tieClaim := fun claim => claim (tieStrong false)

-- Alias at equal errors, domination at a lower error. Both defeat strictness.
theorem sameResources (x y : A) (hy : legal y) (ne : Ne y x)
    (w : work y = work x) (s : size y = size x) (e : err y <= err x) :
    Not (Tradeoffs.Strong legal (raw work err size) x) /\
    (err y = err x -> raw work err size y = raw work err size x) /\
    (err y < err x -> Tradeoffs.Dominates (raw work err size y) (raw work err size x)) := by
  have nw := (noWorseIff work err size x y).mpr (And.intro w.le (And.intro e s.le))
  exact And.intro (fun strong => Tradeoffs.noLoss.mpr nw (strong.2 y hy ne))
    (And.intro (fun eq => by funext i; unfold raw; rw [w,s,eq])
      (fun lt => And.intro nw (Exists.intro 1 lt)))

end
end PriceBridge

#print axioms PriceBridge.noWorseIff
#print axioms PriceBridge.obstructionIff
#print axioms PriceBridge.uniqueStrong
#print axioms PriceBridge.zeroBest
#print axioms PriceBridge.zeroRefuted
#print axioms PriceBridge.tieBest
#print axioms PriceBridge.tieStrong
#print axioms PriceBridge.tieRefuted
#print axioms PriceBridge.sameResources
