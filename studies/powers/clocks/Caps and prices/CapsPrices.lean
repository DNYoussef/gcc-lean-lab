import Tradeoffs
import Missed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CapsPrices
noncomputable section
variable {A : Type} (pass : A -> Prop) (work size : A -> Real)

-- The middle (precision) coordinate is equalized for every passer.
def vector (x : A) (i : Fin 3) : Real :=
  if i = 0 then work x else if i = 1 then 0 else size x

def CapBest (cap : Real) (x : A) : Prop :=
  pass x /\ size x <= cap /\ forall y, pass y -> size y <= cap -> work x <= work y

def UniqueAtOwnCap (x : A) : Prop :=
  CapBest pass work size (size x) x /\ forall y, CapBest pass work size (size x) y -> y = x

theorem losesIff (x y : A) :
    Tradeoffs.Loses (vector work size y) (vector work size x) <->
    work x < work y \/ size x < size y := by
  constructor
  case mp =>
    intro loss
    apply Exists.elim loss
    intro i h
    by_cases effort : i = 0
    case pos =>
      left
      simpa only [vector,if_pos effort] using h
    case neg =>
      by_cases precision : i = 1
      case pos =>
        have bad : (0:Real) < 0 := by simpa only [vector,if_neg effort,if_pos precision] using h
        exact False.elim ((lt_irrefl (0:Real)) bad)
      case neg =>
        right
        simpa only [vector,if_neg effort,if_neg precision] using h
  case mpr =>
    intro h
    cases h with
    | inl w => exact Exists.intro 0 w
    | inr s => exact Exists.intro 2 s

theorem vectorEq (x y : A) : vector work size y = vector work size x <->
    work y = work x /\ size y = size x := by
  constructor
  case mp => intro eq; exact And.intro (congrFun eq 0) (congrFun eq 2)
  case mpr =>
    intro eq
    funext i
    unfold vector
    rw [eq.1,eq.2]

theorem strictIffCap (x : A) :
    Tradeoffs.Strong pass (vector work size) x <-> UniqueAtOwnCap pass work size x := by
  constructor
  case mp =>
    intro hx
    have more (y : A) (hy : pass y) (cap : size y <= size x) (neq : Ne y x) :
        work x < work y := by
      exact ((losesIff work size x y).mp (hx.2 y hy neq)).resolve_right (not_lt_of_ge cap)
    constructor
    case left =>
      refine And.intro hx.1 (And.intro le_rfl ?_)
      intro y hy cap
      by_cases eq : y = x
      next => rw [eq]
      next => exact (more y hy cap eq).le
    case right =>
      intro y byCap
      by_contra neq
      exact (not_lt_of_ge (byCap.2.2 x hx.1 le_rfl)) (more y byCap.1 byCap.2.1 neq)
  case mpr =>
    intro cap
    refine And.intro cap.1.1 ?_
    intro y hy neq
    apply (losesIff work size x y).mpr
    by_cases small : size y <= size x
    case neg => exact Or.inr (lt_of_not_ge small)
    case pos =>
      left
      apply lt_of_le_of_ne (cap.1.2.2 y hy small)
      intro tie
      apply neq
      apply cap.2
      refine And.intro hy (And.intro small ?_)
      intro z hz smallz
      rw [tie.symm]
      exact cap.1.2.2 z hz smallz

theorem capIffParetoAndNoTie (x : A) : UniqueAtOwnCap pass work size x <->
    Tradeoffs.Pareto pass (vector work size) x /\ Tradeoffs.NoTie pass (vector work size) x :=
  (strictIffCap pass work size x).symm.trans (Tradeoffs.criterion pass (vector work size) x)

def bill (p : Real) (x : A) := work x + p*size x
def cross (larger smaller : A) := (work smaller-work larger)/(size larger-size smaller)

def PricedBest (p : Real) (x : A) : Prop :=
  pass x /\ forall y, pass y -> bill work size p x <= bill work size p y

theorem difference (p : Real) (large small : A) (gap : size small < size large) :
    bill work size p large - bill work size p small =
    (p-cross work size large small)*(size large-size small) := by
  unfold bill cross
  field_simp [ne_of_gt (sub_pos.mpr gap)]
  ring

theorem lowerBound (p : Real) (large small : A) (gap : size small < size large) :
    bill work size p small <= bill work size p large <-> cross work size large small <= p := by
  have eq := difference work size p large small gap
  constructor
  case mp =>
    intro h
    apply le_of_not_gt
    intro bad
    have neg := mul_neg_of_neg_of_pos (sub_neg.mpr bad) (sub_pos.mpr gap)
    linarith only [eq,neg,h]
  case mpr =>
    intro h
    have nonneg := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr gap.le)
    linarith only [eq,nonneg]

theorem upperBound (p : Real) (large small : A) (gap : size small < size large) :
    bill work size p large <= bill work size p small <-> p <= cross work size large small := by
  have eq := difference work size p large small gap
  constructor
  case mp =>
    intro h
    apply le_of_not_gt
    intro bad
    have pos := mul_pos (sub_pos.mpr bad) (sub_pos.mpr gap)
    linarith only [eq,pos,h]
  case mpr =>
    intro h
    have nonpos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr gap.le)
    linarith only [eq,nonpos]

theorem rivals (f x s : A) (hf : size x < size f) (hs : size s < size x)
    (conflict : cross work size x s < cross work size f x) (p : Real) :
    bill work size p f < bill work size p x \/ bill work size p s < bill work size p x := by
  by_cases first : bill work size p x <= bill work size p f
  case neg => exact Or.inl (lt_of_not_ge first)
  case pos =>
    right
    apply lt_of_not_ge
    intro second
    have lo := (lowerBound work size p f x hf).mp first
    have hi := (upperBound work size p x s hs).mp second
    exact (not_lt_of_ge (lo.trans hi)) conflict

theorem unsupported (f x s : A) (pf : pass f) (ps : pass s)
    (hf : size x < size f) (hs : size s < size x)
    (conflict : cross work size x s < cross work size f x) (p : Real) :
    Not (PricedBest pass work size p x) := by
  intro best
  cases rivals work size f x s hf hs conflict p with
  | inl fast => exact (not_lt_of_ge (best.2 f pf)) fast
  | inr small => exact (not_lt_of_ge (best.2 s ps)) small

def measuredWork (x : Missed.Frame) : Real := (Missed.cost x).1
def measuredSize (x : Missed.Frame) : Real := (Missed.cost x).2

theorem b006Cap : UniqueAtOwnCap (fun _ => True) measuredWork measuredSize Missed.Frame.middle := by
  apply (strictIffCap _ _ _ _).mp
  refine And.intro trivial ?_
  intro y _ neq
  apply (losesIff _ _ _ _).mpr
  cases Missed.strict y neq with
  | inl h => left; unfold measuredWork; exact_mod_cast h
  | inr h => right; unfold measuredSize; exact_mod_cast h

theorem b006Prices (p : Real) :
    Not (PricedBest (fun _ => True) measuredWork measuredSize p Missed.Frame.middle) := by
  apply unsupported (fun _ => True) measuredWork measuredSize
    Missed.Frame.fast Missed.Frame.middle Missed.Frame.small trivial trivial
  all_goals norm_num [measuredWork,measuredSize,Missed.cost,cross]

def trivialCost (_ : Bool) := (0 : Real)

theorem duplicateControl :
    Tradeoffs.Pareto (fun _ => True) (vector trivialCost trivialCost) false /\
    Not (UniqueAtOwnCap (fun _ => True) trivialCost trivialCost false) := by
  constructor
  case left =>
    refine And.intro trivial ?_
    intro y _ dom
    exact (Tradeoffs.noLoss.mpr (fun _ => le_rfl)) dom.2
  case right =>
    intro unique
    have also : CapBest (fun _ => True) trivialCost trivialCost (trivialCost false) true :=
      And.intro trivial (And.intro le_rfl (fun _ _ _ => le_rfl))
    exact Bool.noConfusion (unique.2 true also)

def lineWork : Missed.Frame -> Real
  | .fast => 0
  | .middle => 1
  | .small => 2
def lineSize : Missed.Frame -> Real
  | .fast => 2
  | .middle => 1
  | .small => 0

theorem equalSlopes : cross lineWork lineSize Missed.Frame.fast Missed.Frame.middle =
    cross lineWork lineSize Missed.Frame.middle Missed.Frame.small := by
  norm_num [cross,lineWork,lineSize]

theorem lineMiddleBest :
    PricedBest (fun _ => True) lineWork lineSize 1 Missed.Frame.middle := by
  refine And.intro trivial ?_
  intro y _
  cases y <;> norm_num [bill,lineWork,lineSize]

end
end CapsPrices

#print axioms CapsPrices.strictIffCap
#print axioms CapsPrices.capIffParetoAndNoTie
#print axioms CapsPrices.vectorEq
#print axioms CapsPrices.lowerBound
#print axioms CapsPrices.upperBound
#print axioms CapsPrices.unsupported
#print axioms CapsPrices.b006Cap
#print axioms CapsPrices.b006Prices
#print axioms CapsPrices.duplicateControl
#print axioms CapsPrices.lineMiddleBest
