import Liquid

/- Continue a service promise after date four. This is a budget
   extension only. The contest payoffs and strategic horizon do not change. -/
set_option autoImplicit false
noncomputable section
namespace Renewal
open Frontier.Reserve Liquid

def period (bad : Bool) (income need : Real) (h : 0 <= need) : Stage :=
  if bad then stage income need h else
    { income := 2*income, rate := 1/5, need := need, floor := 2,
      positive := by norm_num, cost := h, minimum := by norm_num }

def early (a b c : Bool) (rest : List Stage) : List Stage :=
  period a 4 2 (by norm_num) :: period b 7 4 (by norm_num) ::
    period c 9 2 (by norm_num) :: rest

def badDate (z : Real) := stage (10+z) 12 (by norm_num)
def last (z : Real) (b : Bool) :=
  if b then badDate z else period false 10 6 (by norm_num)

def run (z : Real) (a b c : Bool) (tail : List Bool) :=
  early a b c (tail.map (last z))

def dark (z : Real) (n : Nat) := List.replicate n (badDate z)

-- Each scheduled plan can choose purchases and transfers with hindsight.
-- The lower bounds therefore apply to online plans as well.
def canPay (z p cash : Real) :=
  20 <= p /\ forall a b c tail, possible (run z a b c tail) p cash

-- The same rule pays immediately after each observed shock, at every horizon.
def funds (z p cash : Real) :=
  20 <= p /\ forall a b c tail, draws (run z a b c tail) p <= cash

theorem implies (z p cash : Real) (h : funds z p cash) : canPay z p cash :=
  And.intro h.1 (fun a b c t => realize _ _ _ (h.2 a b c t))

-- Replacing an excessive purchase by the minimum can only raise principal.
theorem strip (s : Stage) (t : List Stage) (p cash : Real)
    (h : possible (s::t) p cash) :
    exists x : Real, 0 <= x /\ s.floor <= pay s p x /\
      possible t (p + pay s p x) (cash-x) := by
  rw [possible] at h
  cases h; rename_i spend h
  cases h; rename_i x h
  have h1 : half s p spend + x/2 <= pay s p x := by
    unfold pay half
    linarith only [h.1]
  exact Exists.intro x (And.intro h.2.1 (And.intro (h.2.2.1.trans h1)
    (more _ _ _ _ (by linarith only [h1]) h.2.2.2)))

-- Affine lower support from n bad dates. Extra deposits cannot save
-- enough on the remaining n-1 dates to offset their full cost.
def bill (n : Nat) (z p : Real) :=
  n * (6 - z - p/10) - (n:Real)*((n:Real)-1)/10

theorem repeated (n : Nat) (z p cash : Real) (hn : n <= 21)
    (h : possible (dark z n) p cash) : bill n z p <= cash := by
  induction n generalizing p cash with
  | zero => simpa [bill] using (show 0 <= cash from h)
  | succ n ih =>
    rw [dark,List.replicate_succ] at h
    cases strip _ _ _ _ h; rename_i x hx
    have morecash := ih _ _ (by omega) hx.2.2
    have small : (n:Real) <= 20 := by exact_mod_cast (show n <= 20 by omega)
    have spare := mul_nonneg (show 0 <= 2 - (n:Real)/10 by linarith)
      (sub_nonneg.mpr hx.2.1)
    simp only [pay,badDate,stage,half,bill] at morecash spare
    simp only [bill,Nat.cast_succ]
    linarith only [morecash,spare]

-- Principal on entry to the recurring regime, with no initial transfers.
def enter (p : Real) := 2933/100 + 9261/8000 * (p-20)

theorem enterBound (n : Nat) (z p cash : Real) (hn : n <= 9) (t : List Stage)
    (price : forall x y, possible t x y -> bill n z x <= y)
    (h : possible (early true true true t) p cash) :
    bill n z (enter p) <= cash := by
  unfold early at h
  cases strip _ _ _ _ h; rename_i a ha
  cases strip _ _ _ _ ha.2.2; rename_i b hb
  cases strip _ _ _ _ hb.2.2; rename_i c hc
  have due := price _ _ hc.2.2
  have small : (n:Real) <= 9 := by exact_mod_cast hn
  have ax := mul_nonneg (show 0 <= 1 - (n:Real)*441/8000 by linarith) ha.1
  have bx := mul_nonneg (show 0 <= 1 - (n:Real)*21/400 by linarith) hb.1
  have cx := mul_nonneg (show 0 <= 1 - (n:Real)/20 by linarith) hc.1
  simp [period,stage,pay,half,bill] at due
  unfold bill enter
  linarith only [due,ax,bx,cx]

theorem lower (n : Nat) (z p cash : Real) (hn : n <= 9)
    (h : possible (early true true true (dark z n)) p cash) :
    bill n z (enter p) <= cash :=
  enterBound n z p cash hn _ (fun x y => repeated n z x y (by omega)) h

theorem cut (n : Nat) (z p cash : Real) (hn : n <= 9)
    (h : canPay z p cash) : bill n z (enter p) <= cash := by
  apply lower n z p cash hn
  simpa [run,dark,last] using h.2 true true true (List.replicate n true)


theorem twoBills (p cash : Real) (hp : 20 <= p)
    (h : possible (early true true true (dark 0 2)) p cash) :
    12967/500 <= p+cash := by
  have l := lower 2 0 p cash (by decide) h
  norm_num [bill,enter] at l
  linarith only [l,hp]

theorem bestLower (p cash : Real) (h : canPay 0 p cash) :
    205144/5145 <= p+cash := by
  have b8 := cut 8 _ _ _ (by decide) h
  have b9 := cut 9 _ _ _ (by decide) h
  norm_num [bill,enter] at b8 b9
  linarith only [b8,b9]

theorem bestUnique (p cash : Real) (h : canPay 0 p cash)
    (budget : p+cash <= 205144/5145) :
    p = 33620/1029 /\ cash = 36/5 := by
  have b8 := cut 8 _ _ _ (by decide) h
  have b9 := cut 9 _ _ _ (by decide) h
  norm_num [bill,enter] at b8 b9
  constructor <;> linarith only [b8,b9,budget]

theorem receiptLower (z p cash : Real) (h : canPay z p cash) (cap : p+cash <= 24) :
    5701/3000 <= z := by
  have b6 := cut 6 _ _ _ (by decide) h
  norm_num [bill,enter] at b6
  linarith only [b6,cap,h.1]

-- The remaining list meets a lower receipt floor except for shortfalls
-- totaling at most d. The allowance is paid in cash in the upper bound.
def limited (z : Real) : List Stage -> Real -> Prop
  | [], d => 0 <= d
  | s::t, d => s.floor = 2 /\ 1/10 <= s.rate /\ exists e : Real,
      0 <= e /\ z - 2 - e <= s.income - s.need /\ limited z t (d-e)

theorem extend (z subsidy d : Real) (h : z <= subsidy) (hnet : z <= 16)
    (front : List Bool) (rest : List Stage) (ok : limited z rest d) :
    limited z (front.map (last subsidy) ++ rest) d := by
  induction front with
  | nil => exact ok
  | cons b t ih =>
    rw [List.map_cons,List.cons_append,limited]
    refine And.intro (by cases b <;> rfl) (And.intro
      (by cases b <;> norm_num [last,badDate,period,stage]) (Exists.intro 0
        (And.intro le_rfl (And.intro ?_ (by simpa using ih)))))
    cases b <;> norm_num [last,badDate,period,stage] <;> linarith

theorem normal (z subsidy : Real) (h : z <= subsidy) (hnet : z <= 16)
    (t : List Bool) : limited z (t.map (last subsidy)) 0 := by
  simpa using extend z subsidy 0 h hnet t [] le_rfl

theorem oneStep (z p d : Real) (s : Stage) (t : List Stage) (hp : 0 <= p)
    (ok : limited z (s::t) d) :
    2 <= pay s p (gap s p) /\ exists e : Real,
      gap s p <= max 0 (6-z-p/10) + e /\ limited z t (d-e) := by
  rw [limited] at ok
  refine And.intro (by rw [<- ok.1]; exact gapCovers s p) ?_
  cases ok.2.2; rename_i e he
  refine Exists.intro e (And.intro ?_ he.2.2)
  unfold gap half
  apply max_le (add_nonneg (le_max_left _ _) he.1)
  linarith only [le_max_right (0:Real) (6-z-p/10), he.2.1,
    mul_le_mul_of_nonneg_right ok.2.1 hp,ok.1]

theorem covered (z p d : Real) (tail : List Stage) (hp : 0 <= p) (ok : limited z tail d)
    (self : 6-z <= p/10) : draws tail p <= d := by
  induction tail generalizing p d with
  | nil => exact ok
  | cons s t ih =>
    have st := oneStep z p d s t hp ok
    cases st.2; rename_i e he
    have cost : gap s p <= e := by
      have bound : max 0 (6-z-p/10) <= 0 := max_le le_rfl (by linarith)
      linarith only [bound,he.1]
    have inc := st.1
    have h := ih (p + pay s p (gap s p)) _ (by linarith) he.2 (by linarith)
    rw [draws]
    linarith only [cost,h]

-- If the next n affine shortfalls are nonnegative and every later
-- shortfall vanishes, the bill is an upper bound at every horizon.
theorem upper (n : Nat) (z p q d : Real) (tail : List Stage) (ok : limited z tail d)
    (hp : 0 <= p) (hq : p <= q)
    (finish : 6-z <= (p + 2*n)/10)
    (active : 0 < n -> (p + 2*((n:Real)-1))/10 <= 6-z) :
    draws tail q <= bill n z p + d := by
  induction n generalizing p q d tail with
  | zero =>
    norm_num at finish
    rw [show bill 0 z p = 0 by simp [bill]]
    rw [zero_add]
    exact covered z q d tail (hp.trans hq) ok (by linarith)
  | succ n ih =>
    have a := active (Nat.succ_pos _)
    rw [Nat.cast_succ] at a finish
    have sign : 0 <= 6-z-p/10 := by linarith only [a,(show 0 <= (n:Real) from Nat.cast_nonneg _)]
    have eq : bill (n+1) z p = 6-z-p/10 + bill n z (p+2) := by
      unfold bill
      rw [Nat.cast_succ]
      ring
    rw [eq]
    cases tail with
    | nil =>
      have h := ih (p+2) (p+2) d [] ok (by linarith) le_rfl (by linarith)
        (fun _ => by linarith)
      rw [draws] at h
      rw [draws]
      linarith only [sign,h]
    | cons s t =>
      have st := oneStep z q d s t (hp.trans hq) ok
      cases st.2; rename_i e he
      have inc := st.1
      have cost : gap s q <= 6-z-p/10 + e :=
        he.1.trans (add_le_add_left (max_le sign (by linarith)) _)
      have h := ih (p+2) (q + pay s q (gap s q)) _ t he.2 (by linarith)
        (by linarith) (by linarith) (fun _ => by linarith)
      rw [draws]
      linarith only [cost,h]

theorem advance (b : Bool) (income need p : Real) (hn : 0 <= need)
    (hi : 0 <= income) (hp : 0 <= p) :
    (income-need+p/10)/2 <= half (period b income need hn) p
      (period b income need hn).need := by
  cases b <;> simp [half,period,stage] <;> linarith

theorem free (s : Stage) (p : Real) (t : List Stage)
    (enough : s.floor <= half s p s.need) :
    draws (s::t) p = draws t (p + half s p s.need) := by
  have h0 : gap s p = 0 := max_eq_left (by linarith)
  rw [draws,h0,pay]
  simp

theorem initial (a b c : Bool) (p : Real) (hp : 20 <= p) (t : List Stage) :
    exists q, enter p <= q /\ draws (early a b c t) p = draws t q := by
  let u := period a 4 2 (by norm_num)
  let v := period b 7 4 (by norm_num)
  let w := period c 9 2 (by norm_num)
  let r := p + half u p u.need
  let s := r + half v r v.need
  have A : (4-2+p/10)/2 <= half u p u.need :=
    advance a _ _ _ _ (by norm_num) (by linarith)
  have R : 22 <= r := by unfold r; linarith
  have B : (7-4+r/10)/2 <= half v r v.need :=
    advance b _ _ _ _ (by norm_num) (by linarith)
  have S : 24 <= s := by unfold s; linarith
  have C : (9-2+s/10)/2 <= half w s w.need :=
    advance c _ _ _ _ (by norm_num) (by linarith)
  refine Exists.intro (s + half w s w.need) (And.intro ?_ ?_)
  . unfold enter
    unfold s at C
    unfold s
    unfold r at B C
    unfold r
    linarith only [A,B,C]
  . change draws (u::v::w::t) p = _
    rw [free u p _ (by rw [show u.floor = 2 by cases a <;> rfl]; linarith)]
    change draws (v::w::t) r = _
    rw [free v r _ (by rw [show v.floor = 2 by cases b <;> rfl]; linarith)]
    exact free w s t (by rw [show w.floor = 2 by cases c <;> rfl]; linarith)

theorem bestUpper : funds 0 (33620/1029) (36/5) := by
  refine And.intro (by norm_num) ?_
  intro a b c tail
  unfold run
  cases initial a b c (33620/1029) (by norm_num) (tail.map (last 0))
  rename_i q hq
  rw [hq.2]
  rw [show enter (33620/1029) = 44 by norm_num [enter]] at hq
  have h := upper 8 0 44 q 0 _ (normal 0 0 le_rfl (by norm_num) tail)
    (by norm_num) hq.1 (by norm_num) (fun _ => by norm_num)
  exact le_trans h (by norm_num [bill])

theorem enoughRevenue (z : Real) (h : 5701/3000 <= z) : funds z 20 4 := by
  refine And.intro (by norm_num) ?_
  intro a b c tail
  unfold run
  cases initial a b c 20 le_rfl (tail.map (last z))
  rename_i q hq
  rw [hq.2]
  have he : 2933/100 <= q := by simpa [enter] using hq.1
  have hu := upper 6 (5701/3000) (2933/100) q 0 _ (normal _ z h (by norm_num) tail)
    (by norm_num) he (by norm_num) (fun _ => by norm_num)
  exact hu.trans (by norm_num [bill])

-- A lower bound even with hindsight, attained without it.
theorem price (cap : Real) :
    (exists p cash, p + cash <= cap /\ funds 0 p cash) <-> 205144/5145 <= cap := by
  constructor
  . intro sol
    cases sol; rename_i p h
    cases h; rename_i cash h
    exact le_trans (bestLower p cash (implies _ _ _ h.2)) h.1
  . intro h
    exact Exists.intro _ (Exists.intro _ (And.intro
      (show 33620/1029 + (36:Real)/5 <= cap by linarith) bestUpper))

theorem revenue (z : Real) :
    (exists p cash, p + cash <= 24 /\ funds z p cash) <-> 5701/3000 <= z := by
  constructor
  . intro sol
    cases sol; rename_i p h
    cases h; rename_i cash h
    exact receiptLower _ _ _ (implies _ _ _ h.2) h.1
  . intro h
    exact Exists.intro 20 (Exists.intro 4 (And.intro (by norm_num) (enoughRevenue z h)))

-- One bad date, anywhere after the first three dates, may fail to receive
-- the supplement. It is then lost. There is no claim on later repayment.
def tolerates (z p cash : Real) :=
  funds z p cash /\ forall a b c (before after : List Bool),
    draws (early a b c (before.map (last z) ++ badDate 0 :: after.map (last z))) p <= cash

theorem oneMissingLower (z p cash : Real) (hp : 20 <= p) (cap : p+cash <= 24)
    (h : possible (early true true true (badDate 0 :: dark z 3)) p cash) :
    589/250 <= z := by
  have challenge (x y : Real) (ok : possible (badDate 0 :: dark z 3) x y) :
      bill 4 (3*z/4) x <= y := by
    cases strip _ _ _ _ ok; rename_i a ha
    have due := repeated 3 z _ _ (by decide) ha.2.2
    have keep := ha.2.1
    norm_num [bill,pay,half,badDate,stage] at due keep
    norm_num [bill]
    linarith only [due,keep]
  have due := enterBound 4 (3*z/4) p cash (by decide) _ challenge h
  norm_num [bill,enter] at due
  linarith only [hp,cap,due]

theorem toleratesUpper (z : Real) (h : 589/250 <= z) : tolerates z 20 4 := by
  refine And.intro (enoughRevenue z (by linarith)) ?_
  intro a b c front back
  have ok : limited (589/250) (badDate 0 :: back.map (last z)) (589/250) := by
    rw [limited]
    refine And.intro rfl (And.intro le_rfl (Exists.intro (589/250)
      (And.intro (by norm_num) (And.intro (by norm_num [badDate,stage]) ?_))))
    rw [sub_self]
    exact normal _ _ h (by norm_num) back
  have tail := extend _ _ _ h (by norm_num) front _ ok
  cases initial a b c 20 le_rfl (front.map (last z) ++ badDate 0 :: back.map (last z))
  rename_i q hq
  rw [hq.2]
  have he : 2933/100 <= q := by simpa [enter] using hq.1
  have bound := upper 4 (589/250) (2933/100) q _ _ tail
    (by norm_num) he (by norm_num) (fun _ => by norm_num)
  exact bound.trans (by norm_num [bill])

theorem interrupted (z : Real) :
    (exists p cash, p + cash <= 24 /\ tolerates z p cash) <-> 589/250 <= z := by
  constructor
  . intro sol
    cases sol; rename_i p h
    cases h; rename_i cash h
    apply oneMissingLower _ _ _ h.2.1.1 h.1
    apply realize
    simpa [dark,last] using h.2.2 true true true [] (List.replicate 3 true)
  . intro h
    exact Exists.intro 20 (Exists.intro 4 (And.intro (by norm_num) (toleratesUpper z h)))

end Renewal
