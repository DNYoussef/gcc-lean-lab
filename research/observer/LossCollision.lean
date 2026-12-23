import Intervals

/-! Every comparison, including the positions of both marks, agrees.
The full grids have different magnitudes even when the loss count is known. -/
set_option autoImplicit false
namespace Observer.Intervals.Loss
open Finset

def observed {n : Nat} (f : Fin n -> Grid) (lo hi : Fin n) (total : Nat)
    (holes : Finset Grid) : Prop :=
  let w := uIcc (f lo) (f hi)
  w.card = total /\ holes.card + n = total /\
    (univ.image f).card = n /\ univ.image f = w \ holes

def tall (i : Fin 9) : Grid :=
  if i.val = 0 then (0,0) else ((i.val-1)/4,(i.val-1)%4+2)

def wide (i : Fin 9) : Grid :=
  if i.val = 0 then (0,0) else ((i.val-1)/4+1,(i.val-1)%4)

theorem three_losses :
    observed tall 0 8 12 {(0,1),(1,0),(1,1)} /\
    observed wide 0 8 12 {(0,1),(0,2),(0,3)} /\
    (forall i j, tall i <= tall j <-> wide i <= wide j) /\
    (forall i, tall 0 <= tall i /\ tall i <= tall 8) /\
    Not (tall 2 <= tall 5 \/ tall 5 <= tall 2) /\
    abs (square (chart (tall 0)) (chart (tall 8))) = 5 /\
    abs (square (chart (wide 0)) (chart (wide 8))) = 6 := by
  unfold observed
  refine And.intro (by decide +kernel) (And.intro (by decide +kernel)
    (And.intro (by decide +kernel) (And.intro (by decide +kernel)
      (And.intro (by decide +kernel) ?_))))
  norm_num [tall,wide,square,chart]

def twoRows (step : Nat) (i : Fin 4) : Grid := (i.val/2,i.val%2*step)

theorem two_loss_budget :
    observed (twoRows 1) 0 3 4 {} /\
    observed (twoRows 2) 0 3 6 {(0,1),(1,1)} /\
    (forall i j, twoRows 1 i <= twoRows 1 j <-> twoRows 2 i <= twoRows 2 j) /\
    (forall i, twoRows 1 0 <= twoRows 1 i /\ twoRows 1 i <= twoRows 1 3) /\
    Not (twoRows 1 1 <= twoRows 1 2 \/ twoRows 1 2 <= twoRows 1 1) /\
    abs (square (chart (twoRows 1 0)) (chart (twoRows 1 3))) = 1 /\
    abs (square (chart (twoRows 2 0)) (chart (twoRows 2 3))) = 2 := by
  unfold observed
  refine And.intro (by decide +kernel) (And.intro (by decide +kernel)
    (And.intro (by decide +kernel) (And.intro (by decide +kernel)
      (And.intro (by decide +kernel) ?_))))
  norm_num [twoRows,square,chart]

def line (i : Fin 4) : Grid := (0, if i.val = 3 then 5 else i.val)

def bend (i : Fin 4) : Grid := (i.val/3, min i.val 2)

/-- With a chain of survivors, even the exact original count and both
extrema do not distinguish a null interval from a nonzero interval. -/
theorem two_known_losses :
    observed line 0 3 6 {(0,3),(0,4)} /\
    observed bend 0 3 6 {(1,0),(1,1)} /\
    (forall i j, (line i <= line j <-> i <= j) /\ (bend i <= bend j <-> i <= j)) /\
    abs (square (chart (line 0)) (chart (line 3))) = 0 /\
    abs (square (chart (bend 0)) (chart (bend 3))) = 2 := by
  unfold observed
  refine And.intro (by decide +kernel) (And.intro (by decide +kernel)
    (And.intro (by decide +kernel) ?_))
  norm_num [line,bend,square,chart]

end Observer.Intervals.Loss
#print axioms Observer.Intervals.Loss.three_losses
#print axioms Observer.Intervals.Loss.two_loss_budget
#print axioms Observer.Intervals.Loss.two_known_losses
