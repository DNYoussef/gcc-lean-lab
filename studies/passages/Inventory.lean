import Synergetics.RationalSpace

/- A test of the meaning of "parts considered separately" (Fuller,
   000.129). An instrument reports all six squared lengths, but strips
   the labels identifying the endpoints. Preserve the volume convention
   in Synergetics.RationalTrig.six_edges_measure. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Inventory
open Synergetics Synergetics.RationalTrig

-- Unlabelled inventory: three 1s and three 2s, in any order. Requiring
-- the sum to be nine counts the 2s once each in excess of the six 1s.
def Two (a : Real) := a = 1 \/ a = 2

def Bag (x y t u p q : Real) :=
  Two x /\ Two y /\ Two t /\ Two u /\ Two p /\ Two q /\ x+y+t+u+p+q = 9

def Reports (a b c d : Point) :=
  Bag (edgeSq a b) (edgeSq a c) (edgeSq a d) (edgeSq c d) (edgeSq d b) (edgeSq b c)

-- The number being estimated is four times the squared ratio to the
-- reference tetrahedron volume. It is not the unscaled volume.
def score (a b c d : Point) :=
  4 * (MeasureTheory.volume.real (hull a b c d) /
        MeasureTheory.volume.real (hull v w z apex)) ^ 2

theorem labelled (a b c d : Point) : score a b c d =
    tetraDelta (edgeSq a b) (edgeSq a c) (edgeSq a d)
      (edgeSq c d) (edgeSq d b) (edgeSq b c) :=
  (six_edges_measure a b c d).symm

set_option maxHeartbeats 800000 in
theorem possibilities (a b c d : Point) (h : Reports a b c d) :
    score a b c d = 6 \/ score a b c d = 8 \/ score a b c d = 10 := by
  rw [labelled]
  unfold Reports Bag Two at h
  generalize edgeSq a b = x, edgeSq a c = y, edgeSq a d = t,
    edgeSq c d = u, edgeSq d b = p, edgeSq b c = q at h
  have hx := h.1
  have hy := h.2.1
  have ht := h.2.2.1
  have hu := h.2.2.2.1
  have hp := h.2.2.2.2.1
  have hq := h.2.2.2.2.2.1
  have sum := h.2.2.2.2.2.2
  clear h
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    norm_num [tetraDelta] at *

-- Realize all three possibilities. The squared length stored by edgeSq
-- is half the ordinary coordinate square. In each construction the name
-- refers to the pattern of the three shorter edges.
@[local simp] theorem third (x y t : Real) : (![x,y,t] : Point) 2 = t := rfl

def O : Point := ![0,0,0]
def X : Point := ![Real.sqrt 2,0,0]
def Y : Point := ![0,Real.sqrt 2,0]
def Z : Point := ![0,0,Real.sqrt 2]
def tip : Point := ![Real.sqrt 2,Real.sqrt 2 / 2,Real.sqrt 6 / 2]

theorem path :
    Reports O X Y tip /\ score O X Y tip = 6 := by
  have s := Real.sq_sqrt (show (0:Real) <= 2 by norm_num)
  have t := Real.sq_sqrt (show (0:Real) <= 6 by norm_num)
  have scale : (Real.sqrt 2 / 2 - Real.sqrt 2)^2 = 1/2 := by nlinarith
  rw [labelled]
  norm_num [Reports, Bag, Two, edgeSq, O, X, Y, tip, tetraDelta, div_pow,
    s, t, scale, neg_sq]

theorem star :
    Reports O X Y Z /\ score O X Y Z = 8 := by
  rw [labelled]
  norm_num [Reports, Bag, Two, edgeSq, O, X, Y, Z, tetraDelta]

def A : Point := ![1,1,0]
def B : Point := ![1,0,1]
def C : Point := ![0,1,1]
def hgt : Real := (2 + Real.sqrt 10)/3
def D : Point := fun _ => hgt

theorem triangle :
    Reports A B C D /\ score A B C D = 10 := by
  have t := Real.sq_sqrt (show (0:Real) <= 10 by norm_num)
  have ad : edgeSq A D = 2 := by
    norm_num [edgeSq,A,D,hgt]
    nlinarith
  have cd : edgeSq C D = 2 := by
    norm_num [edgeSq,C,D,hgt]
    nlinarith
  have db : edgeSq D B = 2 := by
    norm_num [edgeSq,B,D,hgt]
    nlinarith
  have one : edgeSq A B = 1 := by norm_num [edgeSq,A,B]
  have two : edgeSq A C = 1 := by norm_num [edgeSq,A,C]
  have three : edgeSq B C = 1 := by norm_num [edgeSq,B,C]
  rw [labelled]
  unfold Reports
  norm_num [Bag, Two, one, two, three, ad, cd, db, tetraDelta]

-- Every deterministic point estimate for this one input bag is a
-- constant e. Worst absolute error two is attainable and unavoidable.
def Covers (e radius : Real) :=
  forall a b c d, Reports a b c d ->
    e - radius <= score a b c d /\ score a b c d <= e + radius

theorem bestPossible (e radius : Real) :
    Covers e radius <-> e - radius <= 6 /\ 10 <= e + radius := by
  constructor
  . intro h
    have lo := (h _ _ _ _ path.1).1
    have hi := (h _ _ _ _ triangle.1).2
    rw [path.2] at lo
    rw [triangle.2] at hi
    exact And.intro lo hi
  . intro ends a b c d h
    rcases possibilities a b c d h with h1 | h1 | h1 <;> constructor <;> linarith

theorem minimax :
    Covers 8 2 /\ (forall e r, Covers e r -> 2 <= r) /\
    (forall e, Covers e 2 -> e = 8) := by
  constructor
  . rw [bestPossible]; norm_num
  constructor
  . intro e r h
    rw [bestPossible] at h
    linarith
  . intro e h
    rw [bestPossible] at h
    linarith

end Fuller.Inventory
