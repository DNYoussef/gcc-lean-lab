import Revision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- The m edges of the alternating path are the m possible worlds.
   The only allowed answer at the first edge is zero and at the last is one.
   At inner edges either matching answer works. -/

set_option autoImplicit false
noncomputable section
namespace PathSeeds
open Finset

-- Odd vertices are records of the first signer, even ones of the second.
def idOf (who : Bool) (obs : Nat) := if who then 2*obs else 2*obs+1

theorem pathEdge (n : Nat) (w : Fin (n+1)) :
    let a := idOf false (Revision.views n false w)
    let b := idOf true (Revision.views n true w)
    (a = w.val /\ b = w.val+1) \/ (b = w.val /\ a = w.val+1) := by
  simp [idOf,Revision.views,Revision.station]
  omega

theorem noCollision (i j : Bool) (x y : Nat) (h : idOf i x = idOf j y) :
    i = j /\ x = y := by
  cases i <;> cases j <;> simp [idOf] at * <;> omega

-- With endpoints fixed, these are the failure probabilities. Conditional
-- on the common draw, the signers randomize independently of one another.
def miss (a b : Real) := a*(1-b)+(1-a)*b
def valid (m : Nat) (p : Nat -> Real) :=
  p 0 = 0 /\ p m = 1 /\ forall j, 0 <= p j /\ p j <= 1

theorem forceEnds (a b : Real) (h : 0 <= a) (g' : b <= 1) :
    miss 0 b <= 1-(1-a)*(1-b) /\ miss a 1 <= 1-a*b := by
  unfold miss
  constructor <;> nlinarith

theorem nonneg (m j : Nat) (p : Nat -> Real) (ok : valid m p) :
    0 <= miss (p j) (p (j+1)) :=
  add_nonneg (mul_nonneg (ok.2.2 j).1 (sub_nonneg.mpr (ok.2.2 (j+1)).2))
    (mul_nonneg (sub_nonneg.mpr (ok.2.2 j).2) (ok.2.2 (j+1)).1)

theorem transition (p : Nat -> Real) (n : Nat) (lo : p 0 <= 1/2) (hi : 1/2 < p n) :
    exists j, j < n /\ p j <= 1/2 /\ 1/2 < p (j+1) := by
  induction n with
  | zero => linarith
  | succ n ih =>
    rcases le_or_gt (p n) (1/2) with h|h
    . exact Exists.intro n (And.intro (Nat.lt_succ_self n) (And.intro h hi))
    . cases ih h
      rename_i j hj
      exact Exists.intro j (And.intro (Nat.lt_succ_of_lt hj.1) hj.2)

theorem half (m : Nat) (p : Nat -> Real) (ok : valid m p) :
    exists j, j < m /\ 1/2 <= miss (p j) (p (j+1)) := by
  cases transition p m (by rw [ok.1]; norm_num) (by rw [ok.2.1]; norm_num)
  rename_i j h
  refine Exists.intro j (And.intro h.1 ?_)
  unfold miss
  nlinarith [mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr h.2.2.le)]

theorem total (m : Nat) (p : Nat -> Real) (ok : valid m p) :
    1 <= (range m).sum (fun j => miss (p j) (p (j+1))) := by
  calc
    (1:Real) = (range m).sum (fun j => p (j+1) - p j) := by
      rw [sum_range_sub,ok.2.1,ok.1,sub_zero]
    _ <= _ := by
      apply sum_le_sum
      intro j _
      unfold miss
      nlinarith [mul_nonneg (ok.2.2 j).1 (sub_nonneg.mpr (ok.2.2 (j+1)).2)]

def cost (r : Nat) (w : Nat -> Real) (p : Nat -> Nat -> Real) (j : Nat) :=
  (range r).sum (fun i => w i * miss (p i j) (p i (j+1)))

def scheme (m r : Nat) (w : Nat -> Real) (p : Nat -> Nat -> Real) :=
  (range r).sum w = 1 /\ forall i, i < r -> 0 <= w i /\ valid m (p i)

def bounded (m r : Nat) (b : Real) :=
  exists w p, scheme m r w p /\ forall j, j < m -> cost r w p j <= b

theorem oneRow (m r : Nat) (w : Nat -> Real) (p : Nat -> Nat -> Real)
    (rows : forall i, i < r -> 0 <= w i /\ valid m (p i))
    (i : Nat) (hi : i < r) :
    exists j, j < m /\ w i <= 2*cost r w p j := by
  cases half m _ (rows i hi).2
  rename_i j hj
  refine Exists.intro j (And.intro hj.1 ?_)
  have h : w i * miss (p i j) (p i (j+1)) <= cost r w p j :=
    single_le_sum (f := fun t => w t * miss (p t j) (p t (j+1)))
      (fun t ht => mul_nonneg (rows t (mem_range.mp ht)).1
        (nonneg m j (p t) (rows t (mem_range.mp ht)).2)) (mem_range.mpr hi)
  linarith [mul_le_mul_of_nonneg_left hj.2 (rows i hi).1]

theorem average (m r : Nat) (w : Nat -> Real) (p : Nat -> Nat -> Real)
    (hs : scheme m r w p) : 1 <= (range m).sum (cost r w p) := by
  have mass := hs.1
  have rows := hs.2
  calc
    (1:Real) = (range r).sum w := mass.symm
    _ <= (range r).sum (fun i => w i *
        (range m).sum (fun j => miss (p i j) (p i (j+1)))) := by
      apply sum_le_sum
      intro i hi
      have a := rows i (mem_range.mp hi)
      simpa using mul_le_mul_of_nonneg_left (total m _ a.2) a.1
    _ = (range m).sum (cost r w p) := by
      simp only [cost,mul_sum]
      exact sum_comm

theorem necessary (m r : Nat) (b : Real) (h : bounded m r b) :
    1 <= (min m (2*r) : Nat)*b := by
  cases h
  rename_i w h
  cases h
  rename_i p hp
  have mass := hp.1.1
  have rows := hp.1.2
  have cap := hp.2
  by_cases short : m <= 2*r
  . rw [min_eq_left short]
    calc
      1 <= (range m).sum (cost r w p) := average m r _ _ hp.1
      _ <= (range m).sum (fun _ => b) := sum_le_sum (fun j hj => cap j (mem_range.mp hj))
      _ = m*b := by simp
  . rw [min_eq_right (by omega)]
    calc
      (1:Real) = (range r).sum w := mass.symm
      _ <= (range r).sum (fun _ => 2*b) := by
        apply sum_le_sum
        intro i hi
        cases oneRow _ _ _ _ rows i (mem_range.mp hi)
        rename_i j hj
        linarith [cap j hj.1, hj.2]
      _ = _ := by simp; ring

-- Divide the first k worlds into adjacent pairs. An odd last world
-- gets a singleton. Idle seed values have zero weight.
def size (k i : Nat) : Real :=
  (min k (2*(i+1)) : Nat) - (min k (2*i) : Nat)
def play (k i j : Nat) : Real :=
  if k <= j then 1 else if j <= 2*i then 0 else if j = 2*i+1 then 1/2 else 1

theorem playOK (k m i : Nat) (kp : 0 < k) (km : k <= m) :
    valid m (play k i) := by
  refine And.intro (by simp [play,Nat.ne_of_gt kp]) (And.intro (by simp [play,km]) ?_)
  intro j
  unfold play
  split_ifs <;> norm_num

theorem sizeTwo (k i : Nat) (h : 2*i+1 < k) : size k i = 2 := by
  unfold size
  rw [min_eq_right (by omega), min_eq_right (by omega)]
  push_cast
  ring

theorem sizeOne (k i : Nat) (h : k = 2*i+1) : size k i = 1 := by
  unfold size
  rw [min_eq_left (by omega), min_eq_right (by omega), h]
  push_cast
  ring

theorem sizeZero (k i : Nat) (h : k <= 2*i) : size k i = 0 := by
  unfold size
  rw [min_eq_left (by omega), min_eq_left h, sub_self]

theorem row (k i j : Nat) :
    size k i * miss (play k i j) (play k i (j+1)) =
    if j < k /\ j/2 = i then 1 else 0 := by
  by_cases h : 2*i+1 < k
  . rw [sizeTwo _ _ h]
    unfold miss play
    split_ifs <;> first | omega | norm_num
  by_cases t : k = 2*i+1
  . rw [sizeOne _ _ t]
    unfold miss play
    split_ifs <;> first | omega | norm_num
  rw [sizeZero _ _ (by omega),zero_mul, if_neg (by omega)]

theorem normalize (k r : Nat) (hk : k <= 2*r) (kp : 0 < k) :
    (range r).sum (fun i => size k i / (k : Real)) = 1 := by
  simp only [div_eq_mul_inv, <- sum_mul]
  unfold size
  rw [sum_range_sub (fun i => ((min k (2*i) : Nat) : Real))]
  rw [min_eq_left hk]
  have nz : Ne (k:Real) 0 := by exact_mod_cast (Nat.ne_of_gt kp)
  simp [nz]

theorem each (k r j : Nat) (hk : k <= 2*r) : cost r (fun i => size k i/k) (play k) j =
    if j < k then 1/(k:Real) else 0 := by
  unfold cost
  simp only [div_mul_eq_mul_div,row]
  by_cases h : j < k
  . simp [h,ite_div, show j/2 < r by omega]
  . simp [h]

theorem possible (m r : Nat) (b : Real) (hm : 2 <= m) (hr : 1 <= r) :
    bounded m r b <-> 1 <= (min m (2*r) : Nat)*b := by
  refine Iff.intro (necessary m r b) ?_
  intro h
  let k := min m (2*r)
  have kp : 0 < k := by unfold k; omega
  have kt : (0:Real) < k := by exact_mod_cast kp
  have hk : k <= 2*r := min_le_right _ _
  have km : k <= m := min_le_left _ _
  have hb : 1/(k:Real) <= b := by
    apply le_of_mul_le_mul_left _ kt
    rw [mul_one_div,div_self kt.ne']
    exact h
  refine Exists.intro (fun i => size k i/k) (Exists.intro (play k)
    (And.intro (And.intro (normalize k r hk kp) ?_) ?_))
  . intro i _
    refine And.intro (div_nonneg ?_ kt.le) (playOK k m i kp km)
    unfold size
    apply sub_nonneg.mpr
    exact_mod_cast (show min k (2*i) <= min k (2*(i+1)) by omega)
  . intro j _
    rw [each k r j hk]
    split
    . exact hb
    . exact le_trans (div_nonneg (by norm_num) kt.le) hb

-- An early observation y can reveal something about the common draw.
-- a y i is the joint mass of y and i. Only the world selector sees y.
def Joint (r t : Nat) (a : Nat -> Nat -> Real) :=
  (range t).sum (fun y => (range r).sum (a y)) = 1 /\
  forall y, y < t -> forall i, i < r -> 0 <= a y i

def Guess (r t : Nat) (a : Nat -> Nat -> Real) (pick : Nat -> Nat) :=
  forall y, y < t -> pick y < r /\ forall i, i < r -> a y i <= a y (pick y)

def score (r t : Nat) (a : Nat -> Nat -> Real) (p : Nat -> Nat -> Real)
    (chooseWorld : Nat -> Nat) :=
  (range t).sum (fun y => cost r (a y) p (chooseWorld y))

theorem canGuess (r t : Nat) (hr : 0 < r) (a : Nat -> Nat -> Real) :
    exists pick, Guess r t a pick := by
  have opt (y : Nat) : exists i, i < r /\ forall j, j < r -> a y j <= a y i := by
    cases exists_max_image (range r) (a y) (Exists.intro 0 (mem_range.mpr hr))
    rename_i i hi
    exact Exists.intro i (And.intro (mem_range.mp hi.1)
      (fun j hj => hi.2 j (mem_range.mpr hj)))
  choose pick hp using opt
  exact Exists.intro pick (fun y _ => hp y)

theorem exposedLower (m r t : Nat) (a : Nat -> Nat -> Real)
    (p : Nat -> Nat -> Real) (pick : Nat -> Nat) (hm : 0 < m)
    (rowok : forall i, i < r -> valid m (p i))
    (joint : Joint r t a) (guess : Guess r t a pick) :
    exists w : Nat -> Nat, (forall y, w y < m) /\
      (range t).sum (fun y => a y (pick y)) <= 2*score r t a p w := by
  have select (y : Nat) : exists j, j < m /\
      (y < t -> a y (pick y) <= 2*cost r (a y) p j) := by
    by_cases h : y < t
    . cases oneRow m r (a y) p (fun i hi => And.intro (joint.2 y h i hi)
        (rowok i hi)) (pick y) (guess y h).1
      rename_i j hj
      exact Exists.intro j (And.intro hj.1 (fun _ => hj.2))
    . exact Exists.intro 0 (And.intro hm (fun ht => False.elim (h ht)))
  choose w hw using select
  refine Exists.intro w (And.intro (fun y => (hw y).1) ?_)
  unfold score
  rw [mul_sum]
  exact sum_le_sum (fun y hy => (hw y).2 (mem_range.mp hy))

theorem exposedUpper (r t : Nat) (a : Nat -> Nat -> Real)
    (pick w : Nat -> Nat) (joint : Joint r t a) (guess : Guess r t a pick) :
    2*score r t a (play (2*r)) w <= (range t).sum (fun y => a y (pick y)) := by
  unfold score
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  have h := mem_range.mp hy
  have top := guess y h
  unfold cost
  rw [mul_sum]
  have eval (i : Nat) (hi : Membership.mem (range r) i) :
      2*(a y i * miss (play (2*r) i (w y)) (play (2*r) i (w y+1))) =
      if w y < 2*r /\ w y/2 = i then a y i else 0 := by
    have hi' := mem_range.mp hi
    have rr := row (2*r) i (w y)
    rw [sizeTwo _ _ (by omega)] at rr
    rw [mul_left_comm,rr]
    split <;> simp
  rw [sum_congr rfl eval]
  by_cases active : w y < 2*r
  . have hi : w y/2 < r := by omega
    simpa [active, hi] using top.2 (w y/2) hi
  . simpa [active] using joint.2 y h _ top.1

-- For a minimal obstruction, all attainable risk vectors have total
-- at least one and every vector placing unit failure on just one world
-- is available. This part does not require a path.
def reciprocal (m : Nat) (L : Nat -> Real) :=
  (range m).sum (fun j => 1/L j)

theorem weightedLower (m : Nat) (p L : Nat -> Real) (b : Real)
    (positive : forall j, j < m -> 0 < L j)
    (tot : 1 <= (range m).sum p) (price : forall j, j < m -> L j*p j <= b) :
    1 <= b*reciprocal m L := by
  unfold reciprocal
  rw [mul_sum]
  refine le_trans tot (sum_le_sum ?_)
  intro j hj
  have h := mem_range.mp hj
  have lp := positive j h
  field_simp
  linarith [price j h]

theorem weightedUpper (m : Nat) (L : Nat -> Real)
    (hm : 0 < m) (positive : forall j, j < m -> 0 < L j) :
    exists p : Nat -> Real, (range m).sum p = 1 /\
      forall j, j < m -> 0 < p j /\ L j*p j = 1/reciprocal m L := by
  let f (j : Nat) := 1/L j
  have pos (j : Nat) (h : j < m) : 0 < f j :=
    div_pos one_pos (positive j h)
  have a : 0 < reciprocal m L :=
    sum_pos (fun i hi => pos i (mem_range.mp hi)) (Exists.intro 0 (mem_range.mpr hm))
  refine Exists.intro (fun j => f j / reciprocal m L) (And.intro ?_ ?_)
  . simp only [div_eq_mul_inv, <- sum_mul]
    change reciprocal m L * Inv.inv (reciprocal m L) = 1
    field_simp
  . intro j hj
    refine And.intro (div_pos (pos j hj) a) ?_
    have h := positive j hj
    unfold f
    field_simp

-- A deterministic cut fails on just one edge. Using that edge as the
-- shared draw implements the reciprocal probabilities above.
def cut (i j : Nat) : Real := if i < j then 1 else 0

theorem cutValid (m i : Nat) (hi : i < m) : valid m (cut i) := by
  refine And.intro (by simp [cut]) (And.intro (by simp [cut,hi]) ?_)
  intro j
  unfold cut
  split <;> norm_num

theorem cutRisk (m j : Nat) (p : Nat -> Real) (hj : j < m) :
    cost m p cut j = p j := by
  have e (i : Nat) : miss (cut i j) (cut i (j+1)) = if i = j then 1 else 0 := by
    unfold miss cut
    split_ifs <;> first | omega | norm_num
  simp [cost,e,hj]

theorem weighted (m : Nat) (L : Nat -> Real) (b : Real)
    (hm : 0 < m) (positive : forall j, j < m -> 0 < L j) :
    (exists r w p, scheme m r w p /\ forall j, j < m -> L j*cost r w p j <= b) <->
      1 <= b*reciprocal m L := by
  constructor
  . intro h
    cases h
    rename_i r h
    cases h
    rename_i w h
    cases h
    rename_i p hp
    exact weightedLower m _ L b positive (average m r w p hp.1) hp.2
  . intro h
    cases weightedUpper m L hm positive
    rename_i w hw
    have a : 0 < reciprocal m L :=
      sum_pos (fun i hi => div_pos one_pos (positive i (mem_range.mp hi)))
        (Exists.intro 0 (mem_range.mpr hm))
    refine Exists.intro m (Exists.intro w (Exists.intro cut
      (And.intro (And.intro hw.1 (fun i hi => And.intro (hw.2 i hi).1.le
        (cutValid m i hi))) ?_)))
    intro j hj
    rw [cutRisk _ _ _ hj,(hw.2 j hj).2]
    field_simp
    linarith

end PathSeeds




