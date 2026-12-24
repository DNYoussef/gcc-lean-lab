import Ballots
import Stewards
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
noncomputable section
namespace Statute

-- A settled trade pays exactly one invoice levy. U is the taxable
-- volume of the portfolio businesses. W and the 300 of other billings
-- are disjoint outside tax bases. All variables are in real units.
def deposit (w W : Real) := w*W + 9
def stake (K U a : Real) := K + a*U
def gain (K U a w z : Real) := (1-w)*stake K U a - K - z*K
def royalty (K U a w z b : Real) := ((9/10)*gain K U a w z - 3 - b)/2
def roll (K U a w z b W : Real) :=
  K + royalty K U a w z b + w*stake K U a + 3/100*U + deposit w W

-- a is the pre-wealth-tax operating margin after the invoice levy.
-- z is a real resource loss per unit of capital after assessment.
theorem resources (K U a w z b W : Real) :
    roll K U a w z b W + royalty K U a w z b + gain K U a w z/10 + b + 3 =
    K + (a+3/100)*U - z*K + deposit w W := by
  unfold roll royalty gain stake
  ring

theorem ceiling (K U a w z b : Real) (h : 0 < stake K U a) :
    2 <= royalty K U a w z b <->
    w <= (a*U - z*K - 10/9*(b+7))/stake K U a := by
  field_simp
  unfold royalty gain stake
  constructor <;> intro hh <;> linarith

-- Gross contest prize s, outside resistance d, group power u, gross
-- continuation v and size n. The same liability is paid after failure.
def offer (u v n s d b relief prize : Real) :=
  let p := u/(u+d+4*b)
  3*v/4 + p*(s+prize) - (1-p)*(6*n+n*relief)

def gap (u v n s d b relief prize : Real) :=
  (v+24*n)*(u+d+4*b) - 4*u*(s+6*n+n*relief+prize)

theorem comparison (u v n s d b relief prize : Real) (pos : 0 < u+d+4*b) :
    offer u v n s d b relief prize < v-n*relief <->
    0 < gap u v n s d b relief prize := by
  have h : (v-n*relief-offer u v n s d b relief prize)*(u+d+4*b) =
      gap u v n s d b relief prize/4 := by
    unfold offer gap
    dsimp
    field_simp
    ring
  rw [<- sub_pos, <- mul_pos_iff_of_pos_right pos, h]
  constructor <;> intro e <;> linarith

-- All seven coalitions, using gross peaceful continuation from each
-- location. Retain the integers to keep each table check in the kernel.
structure Bid where
  u : Nat
  v : Nat
  n : Nat
  deriving DecidableEq

def seven (a b c x y z : Nat) : List Bid :=
  [mk a x 1, mk b y 1, mk c z 1, mk (a+b) (x+y) 2, mk (a+c) (x+z) 2,
   mk (b+c) (y+z) 2, mk (a+b+c) (x+y+z) 3]
where mk := Bid.mk

def finalBids : List Bid :=
  [1,2].flatMap fun d =>
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
  [false,true].flatMap fun c =>
  seven (if a then 12+8*d else 12) (if b then 9+5*d else 9)
      (if c then 6+4*d else 6)
      (if a then 32 else 18) (if b then 23 else 16) (if c then 24 else 14)

def fits (r : Bid) : Bool :=
  decide (0 < r.u /\ 0 < r.n /\ 2*r.u <= r.v+24*r.n /\
     4*r.u*(34+10*r.n) <= (r.v+24*r.n)*(r.u+60))

theorem finalTable :
    finalBids.length = 112 /\ finalBids.all fits = true /\
    Membership.mem finalBids (Bid.mk 28 32 1) := by decide +kernel

def protect (K : Real) := 11 + K/800

def allStrict (K x : Real) :=
  forall r : Bid, Membership.mem finalBids r ->
    0 < gap r.u r.v r.n 34 16 (protect K) x (K/400)

theorem strictIff (K x : Real) (hk : 0 <= K) :
    allStrict K x <-> x < 4 := by
  constructor
  . intro h
    have p := h _ finalTable.2.2
    norm_num [gap,protect] at p
    linarith
  . intro hx r hr
    have p := List.all_eq_true.mp finalTable.2.1 r hr
    simp only [fits, decide_eq_true_eq] at p
    have pu := p.1
    have pn := p.2.1
    have ps := p.2.2.1
    have pi := p.2.2.2
    have hu : 0 < (r.u : Real) := by exact_mod_cast pu
    have hn : 0 < (r.n : Real) := by exact_mod_cast pn
    have s : 2*(r.u:Real) <= r.v+24*(r.n:Real) := by exact_mod_cast ps
    have i : 4*(r.u:Real)*(34+10*(r.n:Real)) <=
        ((r.v:Real)+24*r.n)*(r.u+60) := by exact_mod_cast pi
    have hh := mul_pos hu (mul_pos hn (sub_pos.mpr hx))
    unfold gap protect
    linarith only [hh, i, mul_le_mul_of_nonneg_right s hk]

def bill (w : Real) := 3*(2000*w+9)/100

theorem statutoryLimit (K w : Real) (hk : 0 <= K) :
    allStrict K (bill w) <-> w < 373/6000 := by
  rw [strictIff K _ hk]
  unfold bill
  constructor <;> intro h <;> linarith

-- An owner's growing wealth may translate into power. A is a
-- particularly strong bidder when it has migrated and the boost doubles.
theorem ownerPower (u K b h : Real) (pos : 0 < 26+h+K/400) :
    0 < gap u 32 1 34 16 b h (K/400) <->
    u < 14*(16+4*b)/(26+h+K/400) := by
  have flip (x y z : Real) (hz : 0 < z) : x < y/z <-> x*z < y := by field_simp
  rw [flip _ _ _ pos]
  unfold gap
  constructor <;> intro hh <;> linarith

-- The plateau has 30 percent real output growth, eight completed
-- transfers per K at full demand and one levy per transfer.
def margin : Real := (11/199 + 27/500)/8
def sales (K Y : Real) := min (8*K) Y
def ready (K Y : Real) := 750 <= K /\ 19000 <= Y /\ 6*K <= Y

theorem steadyStep (K Y w z b : Real) (s : ready K Y)
    (b0 : 0 <= b) (b1 : b <= 11 + K/400)
    (lo : 1/200 <= w) (hi : w <= 373/6000)
    (effort : 0 <= z) (loss : z <= 9/16000) :
    2 <= royalty K (sales K Y) margin w z b /\
    ready (roll K (sales K Y) margin w z b 2000) (13/10*Y) := by
  let U := sales K Y
  have hK := s.1
  have hY := s.2.1
  have h6 := s.2.2
  have lower : 6*K <= U := le_min (by linarith) h6
  have upper : U <= Y := min_le_right _ _
  have k0 : 0 <= K := by linarith
  have s0 : 0 <= stake K U margin := by unfold stake margin; linarith
  have q1 := mul_le_mul_of_nonneg_right hi s0
  have q0 := mul_nonneg (show 0 <= w by linarith) s0
  have z1 := mul_le_mul_of_nonneg_right loss k0
  have z0 := mul_nonneg effort k0
  have lim : 2 <= royalty K U margin w z b := by
    have branch : U = 8*K \/ U = Y := min_choice _ _
    unfold royalty gain
    unfold stake margin at *
    cases branch <;> linarith
  refine And.intro lim (And.intro ?_ (And.intro ?_ ?_))
  . change 750 <= roll K U margin w z b 2000
    unfold roll deposit
    linarith
  . linarith
  . change 6 * roll K U margin w z b 2000 <= _
    unfold roll royalty gain deposit
    unfold stake margin at *
    linarith only [hY,h6,upper,q1,hi,z0,b0]

def supported (K Y w z : Real) :=
  2 <= royalty K (sales K Y) margin w z (protect K) /\
  allStrict K (bill w)

theorem continuing (K Y z : Nat -> Real) (w : Real)
    (start : ready (K 0) (Y 0)) (lo : 1/200 <= w) (hi : w < 373/6000)
    (choices : forall t, 0 <= z t /\ z t <= 9/16000)
    (economy : forall t, Y (t+1) = 13/10*Y t)
    (fund : forall t, K (t+1) =
      roll (K t) (sales (K t) (Y t)) margin w (z t) (protect (K t)) 2000) :
    forall t, ready (K t) (Y t) /\ supported (K t) (Y t) w (z t) := by
  have step := fun t => steadyStep (K t) (Y t) w (z t)
  have ok (t) (r : ready (K t) (Y t)) :=
    step t (protect (K t)) r (by unfold protect; linarith only [r.1])
      (by unfold protect; linarith only [r.1]) lo (le_of_lt hi) (choices t).1 (choices t).2
  have viable (t : Nat) : ready (K t) (Y t) := by
    induction t with
    | zero => exact start
    | succ n ih =>
      rw [economy, fund]
      exact (ok n ih).2
  intro t
  have low := (viable t).1
  exact And.intro (viable t) (And.intro (ok t (viable t)).1
    ((statutoryLimit (K t) w (by linarith)).mpr hi))

-- The approach runs for five, six or seven settlement periods. x is
-- last year's growth in excess of 3 percent, d this year's excess.
def rate (x peak : Real) := 1/200 + (peak-1/200)*(100/27)*x
def turn (n j : Nat) : Real := (27/100)*(j:Real)/n
def rising (d : Real) := (11/199 + d/5)/8

def track (i : Nat) (x d : Real) :=
    0 <= x /\ x <= 27/500*i /\ x + 27/700 <= d /\
    d <= 27/100 /\ 27/700*((i:Real)+1) <= d

theorem ramp (n i : Nat) (lo : 5 <= n) (hi : n <= 7) (before : i < n) :
    track i (turn n i) (turn n (i+1)) := by
  have l : (5:Real) <= n := by exact_mod_cast lo
  have h : (n:Real) <= 7 := by exact_mod_cast hi
  have e : (i:Real)+1 <= n := by exact_mod_cast before
  have nn : 0 < (n:Real) := by linarith
  have p : 0 <= (i:Real) := Nat.cast_nonneg _
  unfold track turn
  rw [Nat.cast_add, Nat.cast_one]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    <;> field_simp <;> nlinarith

def corridor (i : Nat) (w d z : Real) :=
   1/200 <= w /\ w <= 373/6000 /\ w <= 1/200 + (343/30000)*i /\
   0 <= z /\ 27/700*((i:Real)+1) <= d /\ d <= 27/100 /\
   (if i = 0 then 49/1000 else 48/1000) <=
      (1-w)*(1+11/199+d/5)-1-z

theorem rates (i : Nat) (x d peak z : Real) (ht : track i x d)
    (base : 1/200 <= peak) (top : peak <= 373/6000)
    (minZ : 0 <= z) (maxZ : z <= 9/16000) :
    corridor i (rate x peak) d z := by
  have hx := ht.1
  have ix := ht.2.1
  have gapx := ht.2.2.1
  have endd := ht.2.2.2.1
  have lim : x <= 27/100 - 27/700 := by linarith
  have lo : 1/200 <= rate x peak := by
    unfold rate
    nlinarith
  have hi : rate x peak <= 1/200+(343/1620)*x := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right top hx]
  refine And.intro lo (And.intro (by linarith) (And.intro (by linarith)
    (And.intro minZ (And.intro ht.2.2.2.2 (And.intro endd ?_)))))
  have pos : 0 <= 1-rate x peak := by linarith
  have mid := mul_le_mul_of_nonneg_left gapx pos
  have prod := mul_le_mul_of_nonneg_right hi
    (show 0 <= 1+11/(199:Real)+(x+27/700)/5 by linarith)
  split
  . next hz =>
    rw [hz] at ix
    norm_num at ix
    have ex : x = 0 := by linarith
    subst x
    linarith
  . linarith only [prod, mid, maxZ, lim, mul_le_mul_of_nonneg_left lim hx]

def spend (t : Nat) (K : Real) :=
  if t = 0 then 0 else if t < 3 then 3 else protect K
def stock (t : Nat) : Real := if t = 0 then 10000 else if t = 1 then 5000 else 2000

def low (i : Nat) : Real :=
  match i with
  | 0 => 159
  | 1 => 258
  | 2 => 357
  | 3 => 465
  | 4 => 599
  | 5 => 766
  | 6 => 974
  | _ => 1233

def high (i : Nat) : Real :=
  match i with
  | 0 => 159
  | 1 => 271
  | 2 => 453
  | 3 => 670
  | 4 => 990
  | 5 => 1430
  | 6 => 2040
  | _ => 2850

def output (i : Nat) : Real :=
  match i with
  | 0 => 10000
  | 1 => 10600
  | 2 => 11700
  | 3 => 13400
  | 4 => 15800
  | 5 => 19300
  | 6 => 24300
  | _ => 31500

def box (i : Nat) (K Y : Real) :=
  low i <= K /\ K <= high i /\ output i <= Y

theorem endBox (i : Nat) (K Y : Real) (q : box i K Y)
    (lo : 5 <= i) (hi : i <= 7) : ready K Y := by
  have a := q.1
  have b := q.2.1
  have c := q.2.2
  unfold ready
  interval_cases i <;> norm_num [low, high, output] at a b c <;>
    exact And.intro (by linarith) (And.intro (by linarith) (by linarith))

def buffered (i : Nat) (K : Real) :=
  if i = 0 then 0 else if i < 3 then 4 else 11 + K/400

theorem spendingRange (i : Nat) (K Y : Real) (early : i < 7) (q : box i K Y) :
    0 <= spend i K /\ spend i K <= buffered i K := by
  have a := q.1
  interval_cases i <;> norm_num [low] at a <;>
    norm_num [spend,protect,buffered] <;> constructor <;> linarith

theorem intervalStep (i : Nat) (K Y w d z paid : Real) (early : i < 7)
    (q : box i K Y) (hw : corridor i w d z)
    (pb : 0 <= paid) (ub : paid <= buffered i K) :
    8*K <= Y /\
    2 <= royalty K (8*K) (rising d) w z paid /\
    box (i+1) (roll K (8*K) (rising d) w z paid (stock i))
      ((1+3/100+d)*Y) := by
  have a := q.1
  have b := q.2.1
  have c := q.2.2
  have wk := hw.1
  have wh := hw.2.1
  have wi := hw.2.2.1
  have dz := hw.2.2.2.1
  have dd := hw.2.2.2.2.1
  have dh := hw.2.2.2.2.2.1
  have lower := hw.2.2.2.2.2.2
  have K0 : 0 <= K := by
    interval_cases i <;> norm_num [low] at a <;> linarith
  have Y0 : 0 <= Y := by
    interval_cases i <;> norm_num [output] at c <;> linarith
  have dl : 0 <= d := by linarith [(Nat.cast_nonneg i : (0:Real) <= i)]
  have sm : 0 <= stake K (8*K) (rising d) := by
    unfold stake rising
    nlinarith
  have g1 := mul_le_mul_of_nonneg_right lower K0
  have d1 := mul_le_mul_of_nonneg_right dd Y0
  have u1 := mul_le_mul_of_nonneg_right wh sm
  have u2 := mul_le_mul_of_nonneg_right dh K0
  have f1 := mul_le_mul_of_nonneg_right wk sm
  have f2 := mul_nonneg dl K0
  have upper : roll K (8*K) (rising d) w z paid (stock i) <=
      133/100*K + deposit w (stock i) := by
    unfold roll royalty gain stake rising
    unfold stake rising at u1
    linarith only [u1,u2,pb,K0, mul_nonneg dz K0]
  have earn : 2 <= royalty K (8*K) (rising d) w z paid := by
    unfold royalty gain stake rising
    interval_cases i <;> norm_num [low,buffered] at a g1 ub <;> linarith only [a,g1,ub]
  have floor : 249/200*K + 2 + deposit w (stock i) <=
      roll K (8*K) (rising d) w z paid (stock i) := by
    unfold roll
    have cash : 1/200*K <= w*stake K (8*K) (rising d) := by
      unfold stake rising at f1
      unfold stake rising
      linarith only [f1,f2,K0]
    linarith only [cash,earn]
  refine And.intro ?_ (And.intro earn ?_)
  . interval_cases i <;> norm_num [high,output] at b c <;> linarith only [b,c]
  . unfold box
    interval_cases i <;>
      norm_num [deposit,stock,low,high,output] at a b c floor upper d1 wi <;> norm_num [low,high,output,stock] <;>
      exact And.intro (by linarith only [a,floor,wk])
        (And.intro (by linarith only [b,upper,wi,wh]) (by linarith only [c,d1]))

-- Avoided private levies per owner. The terminal continuation includes the
-- first later bill. Before settlement 3, adjacent payoffs have equal weight.
def due (i : Nat) (w next : Real) :=
  (if i < 3 then (1:Real) else 3/4)*(deposit w (stock i)/100 + next)
def cents (i : Nat) : Nat :=
  if i = 0 then 800 else if i = 1 then 700 else if i = 2 then 534 else 400

theorem exposure (n : Nat) (peak : Real) (x : Nat -> Real)
    (lo : 5 <= n) (hi : n <= 7)
    (base : 1/200 <= peak) (top : peak < 373/6000)
    (last : x n = bill peak)
    (link : forall i, i < n -> x i = due i (rate (turn n i) peak) (x (i+1))) :
    forall i, i <= n -> x i < (cents i:Real)/100 := by
  have bound : x n < (cents n:Real)/100 := by
    rw [last]
    have h : cents n = 400 := by
      interval_cases n <;> rfl
    rw [h]
    unfold bill
    norm_num
    linarith
  intro i h
  induction h using Nat.decreasingInduction with
  | self => exact bound
  | of_succ i ih hyp =>
    have advance := ramp n i lo hi ih
    have t := rates _ _ _ peak 0 advance base (le_of_lt top) (by norm_num) (by norm_num)
    have a := t.2.1
    have b := t.2.2.1
    rw [link i ih]
    have s : i < 7 := by omega
    interval_cases i <;> norm_num [cents] at hyp b <;>
      norm_num [due, deposit, stock, cents] <;> linarith only [a,b,hyp]

def entryBids (i : Nat) :=
  if i = 0 then seven 2 2 1 54 42 38 else if i = 1 then seven 8 4 2 48 37 34
  else seven 10 7 5 38 29 28
def stakePrize (i : Nat) : Nat := if i = 0 then 18 else if i = 1 then 40 else 37
def backing (i : Nat) : Nat := if i = 0 then 5 else if i = 1 then 4 else 10
def firstBudget (i : Nat) : Nat := if i = 0 then 0 else 3
def cap (i : Nat) : Nat := if i = 0 then 159 else if i = 1 then 271 else 453

def passes (i : Nat) (r : Bid) : Bool :=
  decide (4*r.u*(400*(stakePrize i + 6*r.n) + 4*r.n*cents i + cap i) <
    400*(r.v+24*r.n)*(r.u+backing i+4*firstBudget i))

theorem entryTable :
    (entryBids 0).all (passes 0) = true /\
    (entryBids 1).all (passes 1) = true /\
    (entryBids 2).all (passes 2) = true := by decide +kernel

def clear (i : Nat) (K x : Real) :=
  if i < 3 then forall r : Bid, Membership.mem (entryBids i) r ->
    0 < gap r.u r.v r.n (stakePrize i) (backing i) (spend i K) x (K/400)
  else allStrict K x

theorem earlyStrict (i : Nat) (K Y x : Real) (bound : box i K Y)
    (early : i < 7) (small : x < (cents i:Real)/100) : clear i K x := by
  unfold clear
  split
  . next a =>
    have p : (entryBids i).all (passes i) = true := by
      interval_cases i
      . exact entryTable.1
      . exact entryTable.2.1
      . exact entryTable.2.2
    intro r hr
    have t := List.all_eq_true.mp p r hr
    simp only [passes, decide_eq_true_eq] at t
    have v : 4*(r.u:Real)*(400*((stakePrize i:Real)+6*r.n) +
        4*r.n*cents i + cap i) <
        400*((r.v:Real)+24*r.n)*(r.u+backing i+4*(firstBudget i:Real)) :=
      by exact_mod_cast t
    have bp : spend i K = (firstBudget i:Real) := by
      interval_cases i <;> norm_num [spend,firstBudget]
    have kp : K <= (cap i:Real) := by
      have h := bound.2.1
      interval_cases i <;> norm_num [high] at h <;> norm_num [cap] <;> exact h
    have xu := mul_le_mul_of_nonneg_left kp (Nat.cast_nonneg r.u)
    have xn := mul_le_mul_of_nonneg_left (le_of_lt small)
      (mul_nonneg (Nat.cast_nonneg r.u) (Nat.cast_nonneg r.n))
    rw [bp]
    unfold gap
    linarith only [v,xu,xn]
  . next a =>
    have kh := bound.1
    have k0 : 0 <= K := by
      interval_cases i <;> norm_num [low] at kh <;> linarith
    have eq : cents i = 400 := by
      interval_cases i <;> rfl
    rw [eq] at small
    exact (strictIff K x k0).mpr (by norm_num at small; linarith)

-- Recurse forward on assets and backward on the value of taxes avoided.
def relief (n : Nat) (peak : Real) (i : Nat) : Real :=
  if i < n then due i (rate (turn n i) peak) (relief n peak (i+1))
  else bill peak
termination_by n-i

def run (n : Nat) (peak : Real) (z : Nat -> Real) : Nat -> Prod Real Real
  | 0 => (deposit (1/200) 30000, 10000)
  | i+1 =>
    let prev := run n peak z i
    let K := prev.1
    let Y := prev.2
    let U := sales K Y
    if i < n then
      (roll K U (rising (turn n (i+1))) (rate (turn n i) peak) (z i)
          (spend i K) (stock i),
       (1+3/100+turn n (i+1))*Y)
    else (roll K U margin peak (z i) (protect K) 2000, (13/10)*Y)

def works (n : Nat) (peak : Real) (z : Nat -> Real) :=
  (forall i, i < n ->
    let K := (run n peak z i).1
    let Y := (run n peak z i).2
    0 <= K /\ 2 <= royalty K (sales K Y) (rising (turn n (i+1)))
      (rate (turn n i) peak) (z i) (spend i K) /\ clear i K (relief n peak i)) /\
  (forall j, let s := run n peak z (n+j)
             0 <= s.1 /\ supported s.1 s.2 peak (z (n+j)))

theorem route (n : Nat) (peak : Real) (z : Nat -> Real)
    (lo : 5 <= n) (hi : n <= 7) (base : 1/200 <= peak)
    (choices : forall i, 0 <= z i /\ z i <= 9/16000) :
    works n peak z <-> peak < 373/6000 := by
  constructor
  . intro h
    have r := h.2 0
    exact (statutoryLimit _ _ r.1).mp r.2.2
  intro top
  let K := fun i => (run n peak z i).1
  let Y := fun i => (run n peak z i).2
  have stage (i : Nat) (lt : i < n) (h : box i (K i) (Y i)) :=
    intervalStep i (K i) (Y i) (rate (turn n i) peak) (turn n (i+1)) (z i) (spend i (K i))
      (by omega) h (rates _ _ _ peak _ (ramp n i lo hi lt) base (le_of_lt top)
        (choices i).1 (choices i).2)
      (spendingRange i _ _ (by omega) h).1 (spendingRange i _ _ (by omega) h).2
  have within (i : Nat) (h : i <= n) : box i (K i) (Y i) := by
    induction i with
    | zero => norm_num [box,K,Y,run,deposit,low,high,output]
    | succ i ih =>
      have lt : i < n := h
      have a := stage i lt (ih (le_of_lt lt))
      have full : sales (K i) (Y i) = 8*K i := min_eq_left a.1
      unfold K Y
      rw [run]
      simp only [if_pos lt]
      unfold K Y at full
      rw [full]
      exact a.2.2
  constructor
  . have last : relief n peak n = bill peak := by rw [relief, if_neg (by omega)]
    have eq (i : Nat) (h : i < n) : relief n peak i =
        due i (rate (turn n i) peak) (relief n peak (i+1)) := by
      rw [relief, if_pos h]
    have dueCap := exposure n peak (relief n peak) lo hi base top last eq
    intro i lt
    have h := within i (le_of_lt lt)
    have a := stage i lt h
    have full : sales (K i) (Y i) = 8*K i := min_eq_left a.1
    refine And.intro ?_ (And.intro ?_
      (earlyStrict i _ _ _ h (by omega) (dueCap i (le_of_lt lt))))
    . change 0 <= K i
      have b := h.1
      have l : i < 7 := by omega
      interval_cases i <;> norm_num [low] at b <;> linarith
    . unfold K Y at full
      rw [full]
      exact a.2.1
  . have init := endBox n _ _ (within n (le_refl n)) lo hi
    have result := continuing (fun j => K (n+j)) (fun j => Y (n+j))
      (fun j => z (n+j)) peak init base top (fun j => choices (n+j))
      (by intro j; dsimp only [Y]; rw [<- Nat.add_assoc, run]; simp only [if_neg (show Not (n+j<n) by omega)])
      (by intro j; dsimp only [K,Y]; rw [<- Nat.add_assoc, run]; simp only [if_neg (show Not (n+j<n) by omega)])
    intro j
    have q := (result j).1.1
    exact And.intro (le_trans (by norm_num : (0:Real) <= 750) q) (result j).2

-- Controls use the same forward recursion and charge calculation.
theorem fivePercent : works 6 (1/20) (fun _ => 0) :=
  (route 6 (1/20) (fun _ => 0) (by decide) (by decide) (by norm_num)
    (by intro i; norm_num)).mpr (by norm_num)

theorem tenPercent : Not (works 6 (1/10) (fun _ => 0)) := by
  intro h
  have f := (route 6 (1/10) (fun _ => 0) (by decide) (by decide) (by norm_num)
    (by intro i; norm_num)).mp h
  norm_num at f

-- A sudden return to 3 percent growth after the 5 percent assessment
-- has been announced. A new cash source would be needed in this range.
theorem laggedShock (K : Real) (h : K <= 2000) :
    royalty K (8*K) (rising 0) (1/20) 0 (protect K) < 2 := by
  unfold royalty gain stake rising protect
  linarith

-- A sensitivity test, distinct from the fixed-power route. All members
-- may mobilize 3 percent more power. The cost schedule must also change.
def shield (i : Nat) : Nat := if i = 0 then 0 else 4
def tested (i : Nat) (r : Bid) : Bool :=
  decide (4*(103*r.u)*(400*(stakePrize i+6*r.n)+4*r.n*cents i+cap i) <
    400*(r.v+24*r.n)*(103*r.u+100*(backing i+4*shield i)))

theorem bufferedEntry :
    (entryBids 0).all (tested 0) = true /\
    (entryBids 1).all (tested 1) = true /\
    (entryBids 2).all (tested 2) = true := by decide +kernel

theorem bufferedGap (r : Bid) (hr : Membership.mem finalBids r) (K h u : Real)
    (k : 465 <= K) (hx : h <= 4)
    (hu : 0 <= u) (growth : u <= 103/100*r.u) :
    0 < gap u r.v r.n 34 16 (11 + K/400) h (K/400) := by
  have p := List.all_eq_true.mp finalTable.2.1 r hr
  simp only [fits, decide_eq_true_eq] at p
  have pu : 0 < (r.u:Real) := by exact_mod_cast p.1
  have pn : 0 < (r.n:Real) := by exact_mod_cast p.2.1
  have s : 2*(r.u:Real) <= r.v+24*(r.n:Real) := by exact_mod_cast p.2.2.1
  have i : 4*(r.u:Real)*(34+10*(r.n:Real)) <=
      ((r.v:Real)+24*r.n)*(r.u+60) := by exact_mod_cast p.2.2.2
  let G := (r.v:Real)+24*(r.n:Real)
  have pos : 0 < G := by unfold G; linarith
  have row : 4*(r.u:Real)*(34+10*(r.n:Real)+K/400) <= G*(r.u+60+K/200) := by
    unfold G
    linarith only [i, mul_le_mul_of_nonneg_right s (show 0 <= K by linarith)]
  have boost : 103/100*(60+K/200) < 60+K/100 := by linarith
  have a := mul_le_mul_of_nonneg_left hx (mul_nonneg hu (le_of_lt pn))
  have b := mul_lt_mul_of_pos_left boost (mul_pos pu pos)
  have t := mul_le_mul_of_nonneg_left row hu
  have c := mul_le_mul_of_nonneg_right growth
    (show 0 <= G*(60+K/200) from mul_nonneg (le_of_lt pos) (by linarith))
  unfold gap
  apply lt_of_mul_lt_mul_left _ (le_of_lt pu)
  have d := mul_le_mul_of_nonneg_left a (le_of_lt pu)
  unfold G at *
  linarith only [d,b,t,c]

-- The service floor puts a necessary ceiling on the financeable b.
-- 0.0486 rounds the best nine-tenths net yield UP at 5 percent.
theorem powerCeiling (u K b h : Real) (k : 0 <= K) (hx : 0 <= h)
    (cash : b+7 <= (486/10000)*K)
    (peace : 0 < gap u 32 1 34 16 b h (K/400)) : u < 1089 := by
  by_contra! big
  have p := mul_nonneg (sub_nonneg.mpr big)
    (show 0 <= 26+h+K/400 by linarith)
  unfold gap at peace
  linarith

theorem capOrRoyalty (K U a w b z : Real)
    (k : 0 <= K) (sp : 0 <= b) (loss : 0 <= z)
    (enough : (1+8/10)*(1-w) <= (1+3/10))
    (earn : stake K U a <= (1+11/100)*K) (valid : 0 <= stake K U a) :
    royalty K U a w z b < 2 := by
  have t := mul_le_mul_of_nonneg_right enough valid
  have p := mul_nonneg loss k
  unfold royalty gain
  linarith

-- Connect individual choices to the loss used in the cash recursion.
-- One mandate per manager. Moves can change arbitrarily between dates.
def unitWork (N : Nat) : Real := 1/(2000*N)
def shortfall {N : Nat} (s : Fin N -> Stewards.Move) : Real :=
  1/2000 - Stewards.total (fun i => Stewards.delta (unitWork N) (s i))

theorem range {N : Nat} (hN : 0 < N) (s : Fin N -> Stewards.Move) :
    0 <= shortfall s /\ shortfall s <= 9/16000 := by
  have n : 0 < (N:Real) := by exact_mod_cast hN
  have d : 0 < unitWork N := div_pos (by norm_num) (mul_pos (by norm_num) n)
  have b : (N:Real) * unitWork N = 1/2000 := by
    unfold unitWork
    field_simp
  have x (i : Fin N) :
      -(unitWork N)/8 <= Stewards.delta (unitWork N) (s i) /\
        Stewards.delta (unitWork N) (s i) <= unitWork N := by
    cases s i <;> simp only [Stewards.delta, Stewards.own, Stewards.damage] <;>
      constructor <;> linarith
  have a := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (x i).1)
  have c := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (x i).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a c
  unfold shortfall Stewards.total
  constructor <;> linarith only [a,b,c]

theorem actualGain {N : Nat} (K U a w : Real) (b : Fin N -> Real)
    (p : Equiv (Fin N) (Fin N)) (s : Fin N -> Stewards.Move)
    (baseGains : Stewards.total b = gain K U a w 0 - K/2000) :
    Stewards.total (Stewards.gain b p (K*unitWork N) s) =
      gain K U a w (shortfall s) := by
  have scale (i : Fin N) :
      Stewards.delta (K*unitWork N) (s i) = K*Stewards.delta (unitWork N) (s i) := by
    cases s i <;> simp only [Stewards.delta, Stewards.own, Stewards.damage] <;> ring
  rw [Stewards.accounts, baseGains]
  unfold gain shortfall Stewards.total
  simp_rw [scale]
  rw [<- Finset.mul_sum]
  ring


theorem actualBudget {N : Nat} (hN : 0 < N) (K U a w f e B W : Real)
    (b : Fin N -> Real) (p : Equiv (Fin N) (Fin N)) (s : Fin N -> Stewards.Move)
    (baseGains : Stewards.total b = gain K U a w 0 - K/2000) :
    let d := K*unitWork N
    let paid := Stewards.total (fun i =>
      Stewards.award (1/10) N ((N:Real)/19) (Stewards.total (Stewards.gain b p d s))
        (Stewards.credit b p d f e s i))
    let z := shortfall s
    roll K U a w z B W + royalty K U a w z B + paid + B + 3 =
      K + (a+3/100)*U - z*K + deposit w W := by
  have pos : 0 < (Fintype.card (Fin N) : Real) := by
    rw [Fintype.card_fin]
    exact_mod_cast hN
  have hb := Stewards.corrected_budget b p (K*unitWork N) f e s pos
  dsimp only at hb
  rw [Fintype.card_fin] at hb
  dsimp only
  rw [hb, actualGain _ _ _ _ _ _ _ baseGains]
  linarith only [resources K U a w (shortfall s) B W]

def enact (same : Bool) :=
  Ballots.forced Ballots.roll Ballots.reported (Ballots.service same) 1 (fun y => 3 <= y)

theorem voteAndFinance {N : Nat} (hN : 0 < N) (same : Bool)
    (s : Nat -> Fin N -> Stewards.Move) (n : Nat) (peak : Real)
    (lo : 5 <= n) (hi : n <= 7) (base : 1/200 <= peak) :
    (enact same /\ works n peak (fun i => shortfall (s i))) <->
      same = false /\ peak < 373/6000 := by
  have a : enact same <-> same = false := by
    cases same
    . exact Iff.intro (fun _ => rfl) (fun _ => Ballots.splitApproves)
    . exact Iff.intro (fun b => False.elim (Ballots.sharedAmbiguous.1 b))
        (fun e => by cases e)
  rw [a, route n peak _ lo hi base (fun i => range hN (s i))]

end Statute
