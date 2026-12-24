import Linking
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Participation

-- Win probabilities of a bid when neither, just the first,
-- just the second, or both nonmembers participate.
structure Game where
  none : Rat
  left : Rat
  right : Rat
  both : Rat
  cutoff : Rat
  deriving DecidableEq

-- Coarse correlated responses. No player can lower its expected loss
-- by committing unconditionally to either action. Correlation between
-- the two respondents is allowed. Only bids end play in a contest.
structure Law where
  a : Real
  b : Real
  c : Real
  d : Real
  ha : 0 <= a
  hb : 0 <= b
  hc : 0 <= c
  hd : 0 <= d
  mass : a + b + c + d = 1

noncomputable def risk (g : Game) (z : Law) :=
  z.a*g.none + z.b*g.left + z.c*g.right + z.d*g.both

def reply (g : Game) (k : Real) (z : Law) :=
  z.a*((g.none : Real)-g.left-k) + z.c*((g.right : Real)-g.both-k) <= 0 /\
  z.b*(k-g.none+g.left) + z.d*(k-g.right+g.both) <= 0 /\
  z.a*((g.none : Real)-g.right-k) + z.b*((g.left : Real)-g.both-k) <= 0 /\
  z.c*(k-g.none+g.right) + z.d*(k-g.left+g.both) <= 0

noncomputable def corner (x y : Bool) : Law :=
  {a := if x || y then 0 else 1
   b := if x && !y then 1 else 0
   c := if !x && y then 1 else 0
   d := if x && y then 1 else 0
   ha := by split <;> simp
   hb := by split <;> simp
   hc := by split <;> simp
   hd := by split <;> simp
   mass := by cases x <;> cases y <;> norm_num}

theorem existsReply (g : Game) (k : Real) : exists z, reply g k z := by
  let value (z : Prod Bool Bool) :=
    risk g (corner z.1 z.2) + (if z.1 then k else 0) + (if z.2 then k else 0)
  cases Finset.exists_min_image Finset.univ value Finset.univ_nonempty
  rename_i z hz
  have f := hz.2 (!z.1,z.2) (Finset.mem_univ _)
  have s := hz.2 (z.1,!z.2) (Finset.mem_univ _)
  apply Exists.intro (corner z.1 z.2)
  cases z; rename_i a b
  cases a <;> cases b <;> simp [value, risk, corner] at f s <;>
    simp [reply, corner] <;> constructor <;> linarith

-- Coefficients of three deviations. We do not need the second.
abbrev cert (g : Game) (u v w : Rat) :=
  g.none-u*(g.none-g.left-1/24)-v*(g.none-g.right-1/24) < g.cutoff /\
  g.left-v*(g.left-g.both-1/24) < g.cutoff /\
  g.right-u*(g.right-g.both-1/24)-w*(1/25-g.none+g.right) < g.cutoff /\
  g.both-w*(1/25-g.left+g.both) < g.cutoff

theorem mixture (z : Law) (a b c d t : Real)
    (ha : a < t) (hb : b < t) (hc : c < t) (hd : d < t) :
    z.a*a + z.b*b + z.c*c + z.d*d < t := by
  let h (r s : Real) (r0 : 0 <= r) (hs : s < t) :=
    mul_le_mul_of_nonneg_left hs.le r0
  have atot := congrArg (fun x => x*t) z.mass
  have any : 0 < z.a \/ 0 < z.b \/ 0 < z.c \/ 0 < z.d := by
    by_contra! h0
    linarith [z.mass, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
  have ka := h _ _ z.ha ha
  have kb := h _ _ z.hb hb
  have kc := h _ _ z.hc hc
  have kd := h _ _ z.hd hd
  change (z.a + z.b + z.c + z.d)*t = 1*t at atot
  rcases any with h'|h'|h'|h'
  . linarith [mul_lt_mul_of_pos_left ha h']
  . linarith [mul_lt_mul_of_pos_left hb h']
  . linarith [mul_lt_mul_of_pos_left hc h']
  . linarith [mul_lt_mul_of_pos_left hd h']

theorem certified (g : Game) (u v w : Rat)
    (up : 0 <= u) (vp : 0 <= v) (wp : 0 <= w) (h : cert g u v w)
    (z : Law) (k : Real) (lo : 1/25 <= k) (hi : k <= 1/24)
    (r : reply g k z) : risk g z < g.cutoff := by
  have U : 0 <= (u : Real) := by exact_mod_cast up
  have V : 0 <= (v : Real) := by exact_mod_cast vp
  have W : 0 <= (w : Real) := by exact_mod_cast wp
  have X := mul_nonpos_of_nonneg_of_nonpos U
    (show z.a*((g.none : Real)-g.left-1/24)+z.c*((g.right : Real)-g.both-1/24) <= 0 by
      linarith only [r.1, mul_le_mul_of_nonneg_left hi z.ha, mul_le_mul_of_nonneg_left hi z.hc])
  have Y := mul_nonpos_of_nonneg_of_nonpos V
    (show z.a*((g.none : Real)-g.right-1/24)+z.b*((g.left : Real)-g.both-1/24) <= 0 by
      linarith only [r.2.2.1, mul_le_mul_of_nonneg_left hi z.ha, mul_le_mul_of_nonneg_left hi z.hb])
  have Z := mul_nonpos_of_nonneg_of_nonpos W
    (show z.c*(1/25-(g.none : Real)+g.right)+z.d*(1/25-(g.left : Real)+g.both) <= 0 by
      linarith only [r.2.2.2, mul_le_mul_of_nonneg_left lo z.hc, mul_le_mul_of_nonneg_left lo z.hd])
  have lift {m n : Rat} (lt : m < n) : (m : Real) < n := by exact_mod_cast lt
  have row := mixture z _ _ _ _ _ (lift h.1) (lift h.2.1) (lift h.2.2.1) (lift h.2.2.2)
  push_cast at row
  unfold risk
  linarith only [row,X,Y,Z]

-- Zero capacity pads nonexistent participants. Positive cost makes
-- abstention optimal for a dummy. The first five candidate certificates
-- work for the rows in the paper.
abbrev holds (g : Game) := cert g 0 0 0 \/ cert g 2 0 0 \/
  cert g 0 2 0 \/ cert g 26 0 18 \/ cert g 2 4 0

theorem secure (g : Game) (h : holds g) (z : Law) (k : Real)
    (lo : 1/25 <= k) (hi : k <= 1/24) (r : reply g k z) : risk g z < g.cutoff := by
  rcases h with h|h|h|h|h <;>
    exact certified g _ _ _ (by norm_num) (by norm_num) (by norm_num) h z k lo hi r

def row (base prize b a i j value size : Nat) : Game :=
  let p (s : Nat) := (a : Rat) / (a + base + 4*b + s : Nat)
  let loss := 6*size
  { none := p 0
    left := p i
    right := p j
    both := p (i+j)
    cutoff := ((value : Rat)/4 + loss) / (prize+loss : Nat) }

def seven (base prize b a i j x y z : Nat) : List Game :=
  let r := row base prize b
  [r a i j x 1, r i a j y 1, r j a i z 1,
   r (a+i) j 0 (x+y) 2, r (a+j) i 0 (x+z) 2, r (i+j) a 0 (y+z) 2,
   r (a+i+j) 0 0 (x+y+z) 3]

def endgame (d b : Nat) : List Game :=
  [false,true].flatMap fun x => [false,true].flatMap fun y =>
  [false,true].flatMap fun z =>
    seven 16 34 b (if x then 12+8*d else 12)
      (if y then 9+5*d else 9) (if z then 6+4*d else 6)
      (if x then 32 else 18) (if y then 23 else 16) (if z then 24 else 14)

def initial : List Game :=
  seven 5 18 0 2 2 1 54 42 38 ++ seven 4 40 2 8 4 2 48 37 34 ++
  seven 10 37 0 10 7 5 38 29 28

def verified : List Game -> Bool
  | [] => true
  | g :: rest => decide (holds g) && verified rest

theorem allRows (l : List Game) (ok : verified l = true) {g : Game}
    (mem : Membership.mem l g) (z : Law) (k : Real) (lo : 1/25 <= k) (hi : k <= 1/24)
    (r : reply g k z) : risk g z < g.cutoff := by
  apply secure g _ z k lo hi r
  induction l with
  | nil => simp at mem
  | cons a t ih =>
    simp only [verified, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases List.mem_cons.mp mem with
    | inl e => rw [e]; exact ok.1
    | inr hm => exact ih ok.2 hm

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem spendInitial : verified initial = true := by decide +kernel
theorem spendFour : verified (endgame 1 4) = true := by decide +kernel
theorem spendSeven : verified (endgame 2 7) = true := by decide +kernel
theorem spendTen : verified (endgame 2 10) = true := by decide +kernel

-- A profitable deviation or tie can be shown by a single pure response.
-- Only the following three corners are needed in this example.
abbrev failure (g : Game) :=
  (g.cutoff <= g.none /\ g.none-g.left <= 1/25 /\ g.none-g.right <= 1/25) \/
  (g.cutoff <= g.left /\ 1/24 <= g.none-g.left /\ g.left-g.both <= 1/25) \/
  (g.cutoff <= g.both /\ 1/24 <= g.right-g.both /\ 1/24 <= g.left-g.both)

theorem witness (g : Game) (h : failure g) (k : Real)
    (lo : 1/25 <= k) (hi : k <= 1/24) :
    exists z, reply g k z /\ (g.cutoff : Real) <= risk g z := by
  have lift {m n : Rat} (le : m <= n) : (m : Real) <= n := by exact_mod_cast le
  rcases h with h|h|h
  . have b := lift h.2.1
    have c := lift h.2.2
    push_cast at b c
    apply Exists.intro (corner false false)
    simp [reply, risk, corner]
    exact And.intro (And.intro (by linarith) (by linarith)) h.1
  . have b := lift h.2.1
    have c := lift h.2.2
    push_cast at b c
    apply Exists.intro (corner true false)
    simp [reply, risk, corner]
    exact And.intro (And.intro (by linarith) (by linarith)) h.1
  . have b := lift h.2.1
    have c := lift h.2.2
    push_cast at b c
    apply Exists.intro (corner true true)
    simp [reply, risk, corner]
    exact And.intro (And.intro (by linarith) (by linarith)) h.1

-- A alone, before migration at budgets 0 to 2 and the sole migrant
-- thereafter. These instances occur for both the ordinary and doubled
-- increments. In the doubled case the limiting budget is 7, then
-- 8 and 9 lose strict deterrence again.
def lone (boost b : Nat) : Game :=
  if b <= 2 then row 16 34 b 12 9 6 18 1 else row 16 34 b (12+8*boost) 9 6 32 1

theorem lowerBudgets :
    (forall b : Fin 2, failure (row 4 40 b.val 8 4 2 48 1)) /\
    (forall b : Fin 4, failure (lone 1 b.val)) /\
    (forall b : Fin 7, failure (lone 2 b.val)) /\
    failure (lone 2 8) /\ failure (lone 2 9) := by decide +kernel

theorem reversal (k : Real) (lo : 1/25 <= k) (hi : k <= 1/24) :
    (forall g, Membership.mem (endgame 2 7) g -> forall z,
      reply g k z -> risk g z < g.cutoff) /\
    (reply (lone 2 8) k (corner false false) /\
      ((lone 2 8).cutoff : Real) < risk (lone 2 8) (corner false false)) /\
    (reply (lone 2 9) k (corner false false) /\
      ((lone 2 9).cutoff : Real) = risk (lone 2 9) (corner false false)) /\
    (forall g, Membership.mem (endgame 2 10) g -> forall z,
      reply g k z -> risk g z < g.cutoff) := by
  refine And.intro (fun _ mem z => allRows _ spendSeven mem z k lo hi)
    (And.intro ?_ (And.intro ?_ (fun _ mem z => allRows _ spendTen mem z k lo hi)))
  all_goals
    norm_num [reply, risk, corner, lone, row]
    constructor <;> linarith

theorem spendEleven : verified (endgame 2 11) = true := by decide +kernel

def protectedAt (b : Nat) (k : Real) : Prop :=
  forall g, Membership.mem (endgame 2 b) g -> forall z,
    reply g k z -> risk g z < g.cutoff

-- The authority sets b after a bad final shock. A mandatory program may
-- add one more unit. The first choice protecting both cases is ten.
theorem surcharge (k : Real) (lo : 1/25 <= k) (hi : k <= 1/24) :
    (protectedAt 10 k /\ protectedAt 11 k) /\
      forall b : Nat, protectedAt b k -> protectedAt (b+1) k -> 10 <= b := by
  have h := reversal k lo hi
  refine And.intro (And.intro h.2.2.2 (fun _ hm z => allRows _ spendEleven hm z k lo hi))
    (fun b ok extra => ?_)
  have no8 : Not (protectedAt 8 k) := by
    intro s
    exact (not_lt.mpr h.2.1.2.le) (s (lone 2 8) (by decide +kernel) _ h.2.1.1)
  have no9 : Not (protectedAt 9 k) := by
    intro s
    exact (not_lt.mpr h.2.2.1.2.le) (s (lone 2 9) (by decide +kernel) _ h.2.2.1.1)
  have mem : forall x : Fin 7, Membership.mem (endgame 2 x.val) (lone 2 x.val) := by
    decide +kernel
  by_cases small : b < 7
  . let j := Fin.mk b small
    cases witness _ (lowerBudgets.2.2.1 j) k lo hi; rename_i z hz
    exact False.elim ((not_lt.mpr hz.2) (ok _ (mem j) z hz.1))
  have ne7 : Not (b = 7) := fun eq => no8 (by rw [eq] at extra; exact extra)
  have ne8 : Not (b = 8) := fun eq => no8 (by rw [eq] at ok; exact ok)
  have ne9 : Not (b = 9) := fun eq => no9 (by rw [eq] at ok; exact ok)
  omega

open Frontier.Reserve
noncomputable def bills (last : Nat) : List Year :=
  [Linking.year 3 8 0 0, Linking.year 3 14 2 2,
   Linking.year 3 18 0 0, Linking.year 3 20 4 last]

theorem reserves :
    capital (bills 7) = 190580/9261 /\
    capital (bills 10) = 430580/9261 /\
    capital (bills 11) = 10420/189 := by
  norm_num [bills, capital, cutoff, Linking.year, max_def]

end Participation
