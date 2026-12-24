import Statute

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Capacity
open Statute

-- p prices the future charge a winning bidder could capture. Before a
-- bid the actual receipt can vary at will from floor l to p. Units are
-- millionths of one year's output at full production. A constant base
-- has l = p. In the effort example l = p/2.
def limit (l : Real) : Real :=
  (759272034297775843432365459410866615883 +
   62322098031091702639391332189656000*l) /
  13661690836218764572100926118676303840

def factor (i : Nat) : Real := 103/100 + turn 6 (min 6 (i+1))
def economy : Nat -> Real
  | 0 => 10000
  | i+1 => factor i * economy i

def levy (i : Nat) := rate (turn 6 (min 6 i)) (1/20)
def markup (i : Nat) := rising (turn 6 (min 6 (i+1)))
def title (p : Real) (i : Nat) := p * economy i / 1000000
def gross (i : Nat) : Real := 115/100 + 9/40*(min 6 (i+1) : Nat)
def extra (p : Real) (i : Nat) := (gross i - factor i)*title p i
def discount (i : Nat) : Real := if i < 3 then 1 else 3/4

-- Closed forms make the strict boundary a rational test. Check them
-- against the next-date cash flows below. The tail ratio is 39/40.
def rights (p : Real) (i : Nat) : Real :=
  match i with
  | 0 => 18640313667/40000000000*p
  | 1 => 18520313667/40000000000*p
  | 2 => 18313913667/40000000000*p
  | 3 => 17996057667/40000000000*p
  | 4 => 5880862449/10000000000*p
  | 5 => 19170084087/25000000000*p
  | _ => 36*title p i

def outside (i : Nat) : Real :=
  match i with
  | 0 => 28771/6400
  | 1 => 4999/1280
  | 2 => 20419/6400
  | 3 => 17283/6400
  | 4 => 4737/1600
  | 5 => 1263/400
  | _ => 327/100

theorem upperStage (i : Nat) (h : 6 <= i) :
    factor i = 13/10 /\ gross i = 5/2 /\ levy i = 1/20 /\
    markup i = margin /\ outside i = 327/100 /\ stock i = 2000 /\
    discount i = 3/4 := by
  have eq : i = i - 6 + 6 := by omega
  rw [eq]
  norm_num [factor, gross, levy, markup, margin, outside, stock, discount, rate,
    turn, rising, min_eq_left (show 6 <= i-6+6 by omega),
    min_eq_left (show 6 <= i-6+6+1 by omega)]
  exact And.intro rfl (by omega)

theorem values (i : Nat) (p : Real) :
    outside i = due i (levy i) (outside (i+1)) /\
    rights p i = discount i * (extra p i + rights p (i+1)) /\
    gross i * title p i = title p (i+1) + extra p i /\
    levy i * gross i <= gross i - factor i := by
  by_cases h : i < 6
  . interval_cases i <;>
      norm_num [outside, due, levy, rate, turn, stock, deposit, rights,
        discount, extra, gross, factor, title, economy] <;>
      constructor <;> ring
  . have u := upperStage i (by omega)
    have v := upperStage (i+1) (by omega)
    have y : rights p i = 36*title p i := by
      have eq : i = i - 6 + 6 := by omega
      rw [eq]
      rfl
    have z : rights p (i+1) = 36*title p (i+1) := by
      have eq : i = i - 6 + 6 := by omega
      rw [eq]
      rfl
    rw [y,z]
    norm_num [due, deposit, u.2.2.2.2.1, v.2.2.2.2.1, u.2.2.2.2.2.1,
      u.2.2.1, show Not (i < 3) by omega, u.2.2.2.2.2.2, extra,
      title, economy, u.1, u.2.1]
    constructor <;> ring


-- Convert all columns to a single purchase floor. In the table test
-- every winning group is allowed to seize the project. Necessity needs
-- only the row of A alone, which does own the project.
def bound (i : Nat) (K J : Real) : Real :=
  if i = 0 then 0 else if i = 1 then 9773/3840 + (K/400+J)/9
  else if i = 2 then 97219/39680 + 5*(K/400+J)/31
  else 9 + outside i/2 + K/800 + J/2

def required (i : Nat) (K J b : Real) :=
  0 <= b /\ (i = 0 \/ bound i K J < b)

def beats (i : Nat) (K J b : Real) :=
  if i < 3 then forall r : Bid, Membership.mem (entryBids i) r ->
    0 < gap r.u r.v r.n (stakePrize i) (backing i) b (outside i) (K/400+J)
  else forall r : Bid, Membership.mem finalBids r ->
    0 < gap r.u r.v r.n 34 16 b (outside i) (K/400+J)

theorem necessary (i : Nat) (K J b : Real) (hb : 0 <= b)
    (h : beats i K J b) : required i K J b := by
  refine And.intro hb ?_
  by_cases e : i = 0
  . exact Or.inl e
  right
  by_cases e1 : i = 1
  . subst i
    unfold beats at h
    rw [if_pos (show 1 < 3 by decide)] at h
    have g := h (Bid.mk 8 48 1) (by decide +kernel)
    norm_num [gap, stakePrize, backing, outside, bound] at g
    norm_num [gap, stakePrize, backing, outside, bound]
    linarith only [g]
  by_cases e2 : i = 2
  . subst i
    unfold beats at h
    rw [if_pos (show 2 < 3 by decide)] at h
    have g := h (Bid.mk 10 38 1) (by decide +kernel)
    norm_num [gap, stakePrize, backing, outside, bound] at g
    norm_num [gap, stakePrize, backing, outside, bound]
    linarith
  unfold beats at h
  rw [if_neg (show Not (i < 3) by omega)] at h
  have g := h _ finalTable.2.2
  norm_num [gap,bound,e,e1,e2] at g
  norm_num [gap,bound,e,e1,e2]
  linarith

def startTest (r : Bid) : Bool := decide
  (4*r.u*(18*2+21*r.n+27*2) < 2*(r.v+24*r.n)*(r.u+5))
def earlyTest (s d x a c f g : Nat) (r : Bid) : Bool := decide
  (g*r.u <= f*(r.v+24*r.n) /\
   4*r.u*(6400*s+(38400+x)*r.n)*c <=
     6400*(r.v+24*r.n)*((r.u+d)*c+4*a))
def endTest (r : Bid) : Bool := decide
  (4*r.u*(34+6*r.n) <= (r.v+24*r.n)*(r.u+52))

theorem envelopes :
    (entryBids 0).all startTest = true /\
    (entryBids 1).all (earlyTest 40 4 24995 9773 3840 1 9) = true /\
    (entryBids 2).all (earlyTest 37 10 20419 97219 39680 5 31) = true /\
    finalBids.all endTest = true := by decide +kernel

theorem later (i : Nat) (K J b : Real) (hi : 3 <= i)
    (hK : 0 <= K) (hj : 0 <= J) (hc : bound i K J < b) : beats i K J b := by
  have lim : 0 <= outside i /\ outside i <= 4 := by
    by_cases q : i < 6
    . interval_cases i <;> norm_num [outside]
    . rw [(upperStage i (by omega)).2.2.2.2.1]; norm_num
  simp only [bound, if_neg (show Not (i = 0) by omega), if_neg (show Not (i = 1) by omega),
    if_neg (show Not (i = 2) by omega)] at hc
  rw [beats, if_neg (show Not (i < 3) by omega)]
  intro r hr
  have end0 := List.all_eq_true.mp envelopes.2.2.2 r hr
  have end4 := List.all_eq_true.mp finalTable.2.1 r hr
  simp only [endTest, fits, decide_eq_true_eq] at end0 end4
  have p : 4*(r.u:Real)*(34+6*r.n) <= (r.v+24*(r.n:Real))*(r.u+52) :=
    by exact_mod_cast end0
  have q : 4*(r.u:Real)*(34+10*r.n) <= (r.v+24*(r.n:Real))*(r.u+60) :=
    by exact_mod_cast end4.2.2.2
  have s : 2*(r.u:Real) <= r.v+24*(r.n:Real) := by exact_mod_cast end4.2.2.1
  have h : 0 < (r.u:Real) := by exact_mod_cast end4.1
  have pos : 0 < (r.v:Real)+24*r.n := by linarith
  unfold gap
  linarith only [mul_lt_mul_of_pos_right hc pos, mul_le_mul_of_nonneg_right p
    (sub_nonneg.mpr lim.2), mul_le_mul_of_nonneg_right q lim.1,
    mul_le_mul_of_nonneg_right s (show 0 <= K/400+J by linarith)]


theorem firstThree (i : Nat) (K J b : Real) (hi : i < 3)
    (hK : 0 <= K) (hj : 0 <= J) (small : i = 0 -> K/400+J <= 27)
    (hb : required i K J b) : beats i K J b := by
  have non : 0 <= K/400+J := by linarith
  rw [beats, if_pos hi]
  intro r hr
  interval_cases i
  . have t := List.all_eq_true.mp envelopes.1 r hr
    simp only [startTest, decide_eq_true_eq] at t
    have c : 4*(r.u:Real)*(18*2+21*r.n+27*2) < 2*(r.v+24*(r.n:Real))*(r.u+5) :=
      by exact_mod_cast t
    have hv : 0 <= (r.v:Real)+24*r.n := by positivity
    have hy : (28771:Real)/6400 < 9/2 := by norm_num
    norm_num [gap,stakePrize,backing,outside]
    linarith only [c, mul_nonneg hv hb.1,
      mul_le_mul_of_nonneg_left (small rfl) (show 0 <= (r.u:Real) by positivity),
      mul_le_mul_of_nonneg_left (le_of_lt hy)
        (mul_nonneg (show 0 <= (r.u:Real) by positivity) (show 0 <= (r.n:Real) by positivity))]
  . have t := List.all_eq_true.mp envelopes.2.1 r hr
    simp only [earlyTest, decide_eq_true_eq] at t
    have s : 9*(r.u:Real) <= 1*(r.v+24*(r.n:Real)) := by exact_mod_cast t.1
    have c : 4*(r.u:Real)*(6400*40+(38400+24995)*r.n)*3840 <=
        6400*(r.v+24*(r.n:Real))*((r.u+4)*3840+4*9773) := by exact_mod_cast t.2
    have pos : 0 < (r.n:Real) := by
      exact_mod_cast (show 0 < r.n from List.all_eq_true.mp
        (show (entryBids 1).all (fun e => decide (0 < e.n)) = true by decide) r hr
        |> of_decide_eq_true)
    have hv : 0 < (r.v:Real)+24*r.n := by positivity
    have hb' := hb.2.resolve_left (by decide)
    norm_num [gap,bound,stakePrize,backing,outside] at hb'
    norm_num [gap,bound,stakePrize,backing,outside]
    linarith only [c, mul_le_mul_of_nonneg_right s non, mul_lt_mul_of_pos_right hb' hv]
  . have t := List.all_eq_true.mp envelopes.2.2.1 r hr
    simp only [earlyTest, decide_eq_true_eq] at t
    have s : 31*(r.u:Real) <= 5*(r.v+24*(r.n:Real)) := by exact_mod_cast t.1
    have c : 4*(r.u:Real)*(6400*37+(38400+20419)*r.n)*39680 <=
        6400*(r.v+24*(r.n:Real))*((r.u+10)*39680+4*97219) := by exact_mod_cast t.2
    have pos : 0 < (r.n:Real) := by
      exact_mod_cast (show 0 < r.n from List.all_eq_true.mp
        (show (entryBids 2).all (fun e => decide (0 < e.n)) = true by decide) r hr
        |> of_decide_eq_true)
    have hv : 0 < (r.v:Real)+24*r.n := by positivity
    have hb' := hb.2.resolve_left (by decide)
    norm_num [gap,bound,stakePrize,backing,outside] at hb'
    norm_num [gap,bound,stakePrize,backing,outside]
    linarith only [c, mul_le_mul_of_nonneg_right s non, mul_lt_mul_of_pos_right hb' hv]


-- The policy observes opening K. The impossibility argument uses
-- only the realized path under a constant adverse management loss.
abbrev Policy := Nat -> Real -> Real

def cash (i : Nat) (K z b : Real) :=
  royalty K (sales K (economy i)) (markup i) (levy i) z b
def next (i : Nat) (p K z b : Real) :=
  roll K (sales K (economy i)) (markup i) (levy i) z b (stock i) + extra p i

def balance (receipt : Nat -> Real) (P : Policy) (z : Nat -> Real) : Nat -> Real
  | 0 => 159
  | i+1 =>
    let K := balance receipt P z i
    next i (receipt i) K (z i) (P i K)

def feasible (p l : Real) (P : Policy) :=
  forall receipt : Nat -> Real, (forall i, l <= receipt i /\ receipt i <= p) ->
  forall z : Nat -> Real, (forall i, 0 <= z i /\ z i <= 9/16000) ->
    forall i : Nat, let K := balance receipt P z i
    0 <= K /\ 0 <= P i K /\ 2 <= cash i K (z i) (P i K) /\
      beats i K (rights p i) (P i K)

-- Use zero at date zero. Through date five spend just over the
-- interpolated A floor, then overbuy the variable part by ten percent.
def plan (p l : Real) : Policy := fun i K =>
  if i = 0 then 0 else if i < 6 then
    bound i K (rights p i) + (limit l-p)/1000
  else 11 + 11/10*(K/800 + rights p i/2)

def worst : Real := 9/16000

-- At full turnover, cash and investment for a fixed loss rate are
-- affine in (K, b, p). The actual capped sales cannot do better.
def highCash (i : Nat) (K b : Real) :=
  royalty K (8*K) (markup i) (levy i) worst b
def highNext (i : Nat) (p K b : Real) :=
  roll K (8*K) (markup i) (levy i) worst b (stock i) + extra p i

theorem full (i : Nat) (p K b : Real) (small : i <= 3) :
    next i p K worst b <= highNext i p K b /\
    cash i K worst b <= highCash i K b := by
  have le : sales K (economy i) <= 8*K := min_le_left _ _
  interval_cases i <;>
    norm_num [highCash, highNext, next, cash, royalty, roll, gain, stake,
        levy, markup, rate, turn, rising] <;>
    constructor <;> linarith only [le]


-- These four purchase tests already impose the cap. The three strict
-- inequalities are just the listed solo-A rows at indices 1, 2 and 3.
-- No restriction on the information or memory used to set b is needed.
theorem fourDates (p l : Real) (K b : Nat -> Real)
    (k : K 0 = 159) (b0 : 0 <= b 0)
    (b1 : bound 1 (K 1) (rights p 1) < b 1)
    (b2 : bound 2 (K 2) (rights p 2) < b 2)
    (b3 : bound 3 (K 3) (rights p 3) < b 3)
    (h0 : K 1 <= highNext 0 l (K 0) (b 0))
    (h1 : K 2 <= highNext 1 l (K 1) (b 1))
    (h2 : K 3 <= highNext 2 l (K 2) (b 2))
    (h3 : 2 <= highCash 3 (K 3) (b 3)) : p < limit l := by
  norm_num [bound, rights, outside, highNext, highCash, roll,
    royalty, gain, stake, worst, levy, rate, turn, markup, rising, stock, deposit,
    extra, factor, gross, title, economy, limit] at b1 b2 b3 h0 h1 h2 h3
  norm_num [bound, rights, outside, highNext, highCash, roll,
    royalty, gain, stake, worst, levy, rate, turn, markup, rising, stock, deposit,
    extra, factor, gross, title, economy, limit]
  linarith only [k, b0,b1,b2,b3,h0,h1,h2,h3]

theorem obstruction (p l : Real) (ok : l <= p) (P : Policy) (works : feasible p l P) :
    p < limit l := by
  let K := balance (fun _ => l) P (fun _ => worst)
  let b := fun i => P i (K i)
  have law (i : Nat) (s : i <= 3) :
      required i (K i) (rights p i) (b i) /\
      K (i+1) <= highNext i l (K i) (b i) /\
      2 <= highCash i (K i) (b i) := by
    have h := works (fun _ => l) (by intro j; exact And.intro le_rfl ok)
      (fun _ => worst) (by intro j; norm_num [worst]) i
    exact And.intro (necessary _ _ _ _ h.2.1 h.2.2.2)
      (And.intro (by simpa only [K, b, balance] using (full i l (K i) (b i) s).1)
        (le_trans h.2.2.1 (full i l (K i) (b i) s).2))
  have k : K 0 = 159 := rfl
  have b0 := (law 0 (by decide)).1.1
  have b1 := (law 1 (by decide)).1.2.resolve_left (by decide)
  have b2 := (law 2 (by decide)).1.2.resolve_left (by decide)
  have b3 := (law 3 (by decide)).1.2.resolve_left (by decide)
  have h0 := (law 0 (by decide)).2.1
  have h1 := (law 1 (by decide)).2.1
  have h2 := (law 2 (by decide)).2.1
  have h3 := (law 3 (by decide)).2.2
  exact fourDates p l K b k b0 b1 b2 b3 h0 h1 h2 h3


-- Lower bounds for arbitrary loss paths at full turnover. The cutoffs
-- were computed from the exact affine comparison at index three.
def lane (i : Nat) (K : Real) : Prop :=
  match i with
  | 0 => K = 159
  | 1 => 259 <= K /\ K <= 260
  | 2 => 398 <= K /\ K <= 402
  | 3 => 556 <= K /\ K <= 565
  | 4 => 771 <= K /\ K <= 791
  | 5 => 1070 <= K /\ K <= 1106
  | _ => 1482 <= K /\ K <= 1541

theorem approach (p l q K z : Real) (i : Nat) (h : i < 6)
    (px : 0 <= p) (cap : p < limit l) (hl : 0 <= l) (hq : l <= q /\ q <= p)
    (hz : 0 <= z /\ z <= worst) (inbox : lane i K) :
    let b := plan p l i K
    0 <= K /\ 0 <= b /\ beats i K (rights p i) b /\
    (i = 3 \/ 2 <= cash i K z b) /\
    highCash i K b <= cash i K z b /\
    highNext i l K b <= next i q K z b /\ lane (i+1) (next i q K z b) := by
  have h0 : 0 <= K /\ 8*K <= economy i := by
    interval_cases i <;> norm_num [lane, economy, factor, turn] at inbox <;> norm_num [economy, factor, turn] <;>
      constructor <;> linarith
  have drop := mul_le_mul_of_nonneg_right hz.2 h0.1
  have low := mul_nonneg hz.1 h0.1
  have fullSale : sales K (economy i) = 8*K := min_eq_left h0.2
  have boundJ : 0 <= rights p i := by
    interval_cases i <;> norm_num [rights] <;> positivity
  have hb : required i K (rights p i) (plan p l i K) := by
    interval_cases i <;>
      norm_num [plan, required, bound, outside] <;>
      (try constructor) <;> linarith only [cap, h0.1, boundJ]
  have cover : beats i K (rights p i) (plan p l i K) := by
    by_cases e : i < 3
    . refine firstThree _ _ _ _ e h0.1 boundJ ?_ hb
      intro j
      subst i
      norm_num [lane, rights, limit] at cap inbox
      norm_num [lane, rights, limit]
      linarith
    . exact later i _ _ _ (by omega) h0.1 boundJ (hb.2.resolve_left (by omega))
  refine And.intro h0.1 (And.intro hb.1 (And.intro cover ?_))
  unfold cash next highCash highNext
  rw [fullSale]
  clear hb cover boundJ fullSale hz h0
  interval_cases i <;>
    norm_num [lane, plan, bound, rights, outside, limit, roll, royalty, gain,
      stake, worst, levy, rate, turn, markup, rising, stock, deposit,
      extra, factor, gross, title, economy] at cap inbox drop <;>
    norm_num [lane, plan, bound, rights, outside, limit, roll, royalty, gain,
      stake, worst, levy, rate, turn, markup, rising, stock, deposit,
      extra, factor, gross, title, economy] <;>
    repeat' apply And.intro
  all_goals linarith

theorem tight (p l A B C : Real) (cap : p < limit l)
    (a : highNext 0 l 159 (plan p l 0 159) <= A)
    (b : highNext 1 l A (plan p l 1 A) <= B)
    (c : highNext 2 l B (plan p l 2 B) <= C) :
    2 <= highCash 3 C (plan p l 3 C) := by
  norm_num [highNext, highCash, plan, bound, rights, outside, limit, roll,
      royalty, gain, stake, worst, levy, rate, turn, markup, rising, stock, deposit,
      extra, factor, gross, title, economy] at *
  linarith


def band (K Y : Real) := 23818 <= Y /\ 9*Y <= 200*K /\ 6*K <= Y
def bufferedB (K X : Real) := 11 + 11/10*(K/800+18*X)

theorem preserve (K X Y z R : Real) (hr : 0 <= R /\ R <= X) (hy : band K Y)
    (hx : 0 <= X) (hi : 1000000*X <= 56*Y) (hz : 0 <= z /\ z <= worst) :
    2 <= royalty K (sales K Y) margin (1/20) z (bufferedB K X) /\
    band (roll K (sales K Y) margin (1/20) z (bufferedB K X) 2000
      + 6/5*R) (13/10*Y) := by
  unfold band at hy
  have pos : 0 <= K := by linarith
  have bad := mul_le_mul_of_nonneg_right hz.2 pos
  have good := mul_nonneg hz.1 pos
  unfold worst at bad
  unfold band roll royalty bufferedB gain stake margin deposit
  have sale : sales K Y = 8*K \/ sales K Y = Y := min_choice _ _
  have life : sales K Y <= Y := min_le_right _ _
  have man : sales K Y <= 8*K := min_le_left _ _
  rcases sale with a | a <;> rw [a] <;> repeat' apply And.intro
  all_goals linarith only [hy,hx,hi,bad,good,a,life,man,hr]

theorem tail (p l q K z : Real) (hl : 0 <= l) (hq : l <= q /\ q <= p) (i : Nat) (late : 6 <= i)
    (hp : 0 <= p) (ht : p < limit l) (hz : 0 <= z /\ z <= worst)
    (inside : band K (economy i)) :
    let b := plan p l i K
    0 <= K /\ 0 <= b /\ 2 <= cash i K z b /\ beats i K (rights p i) b /\
      band (next i q K z b) (economy (i+1)) := by
  have y := inside.1
  have hk : 0 <= K := by linarith [inside.2.1]
  have y0 : 0 <= economy i := by linarith
  have tax : 0 <= title p i := by unfold title; positivity
  have rate : p <= 56 := by unfold limit at ht; linarith
  have maxX : 1000000*title p i <= 56*economy i := by
    unfold title
    linarith only [mul_le_mul_of_nonneg_right rate y0]
  have j : rights p i = 36*title p i := by
    have eq : i = i - 6 + 6 := by omega
    rw [eq]
    rfl
  have b : plan p l i K = bufferedB K (title p i) := by
    rw [plan, if_neg (show Not (i = 0) by omega),
        if_neg (show Not (i < 6) by omega),j]
    unfold bufferedB
    ring
  have u := upperStage i late
  have smaller : 0 <= title q i /\ title q i <= title p i := by
    unfold title
    constructor
    . exact div_nonneg (mul_nonneg (le_trans hl hq.1) y0) (by norm_num)
    . exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq.2 y0) (by norm_num)
  have a := preserve _ _ _ _ _ smaller inside tax maxX hz
  have hb : bound i K (rights p i) < bufferedB K (title p i) := by
    rw [bound, if_neg (show Not (i = 0) by omega),
      if_neg (show Not (i = 1) by omega), if_neg (show Not (i = 2) by omega),
      u.2.2.2.2.1,j]
    unfold bufferedB
    linarith
  have payable : 0 <= bufferedB K (title p i) := by unfold bufferedB; positivity
  have x : extra q i = 6/5*title q i := by rw [extra,u.2.1,u.1]; ring
  dsimp only
  rw [b, cash, next, economy, u.1, u.2.2.2.1, u.2.2.1, u.2.2.2.2.2.1, x]
  exact And.intro hk (And.intro payable (And.intro a.1 (And.intro
    (later _ _ _ _ (by omega) hk (by rw [j]; positivity) hb) a.2)))

-- Even a signed bridge can fail on expiry. This implication needs
-- only the A row, irrespective of available income and future ballots.
theorem expiry (K J b : Real) (i : Nat) (hi : 6 <= i)
    (hk : 0 <= K) (hj : 0 <= J) (hb : 0 <= b) (old : b <= 10) :
    Not (beats i K J b) := by
  intro s
  have a := (necessary _ _ _ _ hb s).2.resolve_left (by omega)
  rw [bound, if_neg (show Not (i = 0) by omega), if_neg (show Not (i = 1) by omega),
    if_neg (show Not (i = 2) by omega), (upperStage i hi).2.2.2.2.1] at a
  linarith

theorem delivery (K J : Real) (hk : 0 <= K) (hj : 0 <= J)
    (q : Real) (hq : 91/100 <= q) :
    11 + K/800 + J/2 <= 11 + q*(11/10*(K/800 + J/2)) := by
  have a := mul_le_mul_of_nonneg_right hq
    (show 0 <= 11/10*(K/800 + J/2) by positivity)
  linarith


theorem construct (p l : Real) (hl : 0 <= l) (hp : 0 <= p) (cap : p < limit l) :
    feasible p l (plan p l) := by
  intro y hy z hz
  let K := balance y (plan p l) z
  have step (i : Nat) : K (i+1) = next i (y i) (K i) (z i) (plan p l i (K i)) := rfl
  have law (i : Nat) (hi : i < 6) (s : lane i (K i)) :=
    approach p l (y i) (K i) (z i) i hi hp cap hl (hy i) (hz i) s
  have track (i : Nat) (hi : i <= 6) : lane i (K i) := by
    induction i with
    | zero => exact (show K 0 = 159 from rfl)
    | succ i ih =>
      rw [step]
      exact (law i (by omega) (ih (by omega))).2.2.2.2.2.2
  have first (i : Nat) (hi : i < 6) := law i hi (track i (by omega))
  have low (i : Nat) (hi : i < 6) :
      highNext i l (K i) (plan p l i (K i)) <= K (i+1) := by
    rw [step]
    exact (first i hi).2.2.2.2.2.1
  have pay : 2 <= highCash 3 (K 3) (plan p l 3 (K 3)) :=
    tight _ l (K 1) (K 2) _ cap (low 0 (by decide)) (low 1 (by decide)) (low 2 (by decide))
  have endgame (i : Nat) (hi : 6 <= i) : band (K i) (economy i) := by
    induction i, hi using Nat.le_induction with
    | base =>
      have t := track 6 (by decide)
      norm_num [lane] at t
      norm_num [band,economy,factor,turn]
      constructor <;> linarith
    | succ j hj ih =>
      rw [step]
      exact (tail p l (y j) (K j) (z j) hl (hy j) j hj hp cap (hz j) ih).2.2.2.2
  intro i
  by_cases s : i < 6
  . have a := first i s
    refine And.intro a.1 (And.intro a.2.1 (And.intro ?_ a.2.2.1))
    rcases a.2.2.2.1 with e | funded
    . subst i
      exact le_trans pay a.2.2.2.2.1
    . exact funded
  . have a := tail p l (y i) (K i) (z i) hl (hy i) i (by omega) hp cap (hz i) (endgame i (by omega))
    exact And.intro a.1 (And.intro a.2.1 (And.intro a.2.2.1 a.2.2.2.1))

theorem sharp (p l : Real) (hl : 0 <= l) (ok : l <= p) :
    (Exists fun P : Policy => feasible p l P) <-> p < limit l := by
  constructor
  . intro h
    cases h with
    | intro P hP => exact obstruction p l ok P hP
  . intro c
    exact Exists.intro (plan p l) (construct p l hl (le_trans hl ok) c)

def compulsory : Real :=
  759272034297775843432365459410866615883 /
  13599368738187672869461534786486647840

def incentive : Real :=
  (4/3)*(759272034297775843432365459410866615883 /
  13630529787203218720781230452581475840)

theorem calibrated (a : Real) (ha : 0 <= a) :
    ((Exists fun P : Policy => feasible a a P) <-> a < compulsory) /\
    ((Exists fun P : Policy => feasible (3*a/4) (3*a/8) P) <-> a < incentive) := by
  rw [sharp a a ha le_rfl, sharp (3*a/4) (3*a/8) (by linarith) (by linarith)]
  norm_num [compulsory, incentive, limit]
  constructor <;> constructor <;> intro h <;> linarith

theorem location : 55831417/1000000 < compulsory /\ compulsory < 55831418/1000000 /\
    74271706/1000000 < incentive /\ incentive < 74271707/1000000 := by
  norm_num [compulsory, incentive]


-- Actual deployment may lose up to nine percent of the variable
-- purchase. It remains sufficient with a uniform utility margin.
theorem uniform (r : Bid) (hr : Membership.mem finalBids r)
    (J b : Real) (hj : 0 <= J) (hb : 11 + (1001/1000)*(J/2) <= b) :
    offer r.u r.v r.n 34 16 b (327/100) J + 1/200 <
      (r.v:Real) - r.n*(327/100) := by
  have t := List.all_eq_true.mp finalTable.2.1 r hr
  simp only [fits, decide_eq_true_eq] at t
  have u : 1 <= (r.u:Real) := by exact_mod_cast (show 1 <= r.u from t.1)
  have n : 1 <= (r.n:Real) := by exact_mod_cast (show 1 <= r.n from t.2.1)
  have s : 2*(r.u:Real) <= r.v+24*(r.n:Real) := by exact_mod_cast t.2.2.1
  have c : 4*(r.u:Real)*(34+10*r.n) <= (r.v+24*(r.n:Real))*(r.u+60) :=
    by exact_mod_cast t.2.2.2
  have den : 0 < (r.u:Real)+16+4*b := by linarith
  have v : 24 <= (r.v:Real)+24*r.n := by linarith [show 0 <= (r.v:Real) by positivity]
  have more := mul_nonneg
    (show 0 <= (r.v:Real)+24*r.n-1/50 by linarith) (sub_nonneg.mpr hb)
  have g : ((r.v:Real) - r.n*(327/100) -
      offer r.u r.v r.n 34 16 b (327/100) J - 1/200)*(r.u+16+4*b) > 0 := by
    unfold offer
    dsimp
    field_simp
    linarith only [c,u,more,hj,mul_le_mul_of_nonneg_right v hj,
      mul_le_mul_of_nonneg_right s hj, mul_le_mul_of_nonneg_left n
        (show 0 <= (r.u:Real) by positivity)]
  have m := pos_of_mul_pos_left g den.le
  linarith

theorem lostProtection (J q : Real) :
    0 < gap 28 32 1 34 16 (11+q*J/2) (327/100) J <->
      (1-q)*J < 73/100 := by
  unfold gap
  constructor <;> intro h <;> linarith

end Capacity
