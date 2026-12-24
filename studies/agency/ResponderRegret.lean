import Participation

/- Additive losses relative to the best fixed response. The units are
   fractions of a responder's loss from a successful bid. -/
set_option autoImplicit false
namespace Regret
open Participation
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def permitted (u v : Real) (g : Game) (k : Real) (z : Law) :=
  z.a*((g.none : Real)-g.left-k) + z.c*((g.right : Real)-g.both-k) <= u /\
  z.b*(k-g.none+g.left) + z.d*(k-g.right+g.both) <= u /\
  z.a*((g.none : Real)-g.right-k) + z.b*((g.left : Real)-g.both-k) <= v /\
  z.c*(k-g.none+g.right) + z.d*(k-g.left+g.both) <= v

def near (e : Real) (g : Game) (k : Real) (z : Law) :=
  permitted e e g k z

theorem exactResponse (g : Game) (k : Real) (z : Law) :
    near 0 g k z <-> reply g k z := Iff.rfl

theorem weaken {g : Game} {k e t : Real} {z : Law} (h : near e g k z) (he : e <= t) :
    near t g k z :=
  And.intro (h.1.trans he) (And.intro (h.2.1.trans he)
    (And.intro (h.2.2.1.trans he) (h.2.2.2.trans he)))

noncomputable def limit : Real := 319/2947680

-- At seven on the adverse branch the binding bid comes from A alone,
-- after A alone migrates. Combine B always joining with C always leaving.
theorem splitUpper (z : Law) (k u v : Real) (lo : 1/25 <= k) (hi : k <= 1/24)
    (r : permitted u v (lone 2 7) k z) :
    risk (lone 2 7) z <= 28/81 + 28*u + 34244/2871*v := by
  have B := r.1
  have C := r.2.2.2
  norm_num [lone, row] at B C
  norm_num [risk, lone, row]
  linarith only [z.mass, B, C, z.hd,
    mul_le_mul_of_nonneg_left hi z.ha, mul_le_mul_of_nonneg_left hi z.hc,
    mul_le_mul_of_nonneg_left lo z.hd]

theorem tightUpper (z : Law) (k e : Real) (lo : 1/25 <= k) (hi : k <= 1/24)
    (r : near e (lone 2 7) k z) :
    risk (lone 2 7) z <= 28/81 + (28 + 34244/2871)*e := by
  linarith only [splitUpper z k e e lo hi r]

-- Two different tolerances at the binding history. The worst cost
-- remains the right endpoint everywhere in the indicated rectangle.
theorem attains (u v : Real) (lu : 0 <= u) (hu : u <= 1/6000)
    (lv : 0 <= v) (hv : v <= 1/6000) :
    exists z, permitted u v (lone 2 7) (1/24) z /\
      risk (lone 2 7) z = 28/81 + 28*u + 34244/2871*v := by
  let z : Law :=
    { a := 648*u + 79704/319*v
      b := 1 - (648*u + 79704/319*v) - 936/11*v
      c := 936/11*v
      d := 0
      ha := by linarith
      hb := by linarith
      hc := by linarith
      hd := le_rfl
      mass := by ring }
  refine Exists.intro z ?_
  norm_num [z,permitted,lone,row,risk]
  repeat' apply And.intro
  all_goals linarith

-- For the binding history alone we can ask about an upper bound on
-- total regret when neither responder has a separate cap.
theorem pooled (budget : Real) :
    (forall u v k : Real, 0 <= u -> 0 <= v -> u + v <= budget ->
       1/25 <= k -> k <= 1/24 -> forall z, permitted u v (lone 2 7) k z ->
       risk (lone 2 7) z < 7/20) <-> budget < 1/6480 := by
  constructor
  . intro h
    by_contra! big
    cases attains (1/6480) 0 (by norm_num) (by norm_num)
      le_rfl (by norm_num) with
    | intro z witness =>
      have low := h (1/6480) 0 (1/24) (by norm_num) le_rfl (by linarith)
        (by norm_num) le_rfl z witness.1
      linarith [witness.2]
  . intro b u v k _ _ sum lo hi z hz
    linarith [splitUpper z k u v lo hi hz]

noncomputable def exampleLaw (t : Real) (lo : 0 <= t) (hi : t <= 1/10) : Law :=
  { a := 1989/20470 + t
    b := 7317/8188 - t
    c := 377/40940
    d := 0
    ha := by linarith
    hb := by linarith
    hc := by norm_num
    hd := le_rfl
    mass := by ring }

theorem tightLower (t : Real) (lo : 0 <= t) (hi : t <= 1/10) :
    near (limit + t/648) (lone 2 7) (1/24) (exampleLaw t lo hi) /\
    risk (lone 2 7) (exampleLaw t lo hi) =
      ((lone 2 7).cutoff : Real) + t * (7/162) := by
  norm_num [near,permitted,limit,lone,row,exampleLaw,risk]
  repeat' apply And.intro
  all_goals linarith

theorem tieOrBetter (e : Real) (he : limit <= e) :
    exists z, near e (lone 2 7) (1/24) z /\
      ((lone 2 7).cutoff : Real) <= risk (lone 2 7) z := by
  have h := tightLower 0 le_rfl (by norm_num)
  refine Exists.intro _ (And.intro (weaken h.1 (by linarith)) ?_)
  have res := h.2
  rw [res]
  simp

theorem profitable (e : Real) (he : limit < e) :
    exists z, near e (lone 2 7) (1/24) z /\
      ((lone 2 7).cutoff : Real) < risk (lone 2 7) z := by
  let t := min (1/10) (648*(e-limit))
  have hp : 0 < t := lt_min (by norm_num) (by linarith)
  have ht : limit + t/648 <= e := by linarith [show t <= 648*(e-limit) from min_le_right _ _]
  have h := tightLower t hp.le (min_le_left _ _)
  exact Exists.intro _ (And.intro (weaken h.1 ht) (by linarith only [hp,h.2]))

-- All remaining rows allow the larger tolerance 1/6000.
abbrev cushion (g : Game) (u v w : Rat) :=
  cert {g with cutoff := g.cutoff - (u+v+w)/6000} u v w

theorem margin (g : Game) (u v w : Rat)
    (up : 0 <= u) (vp : 0 <= v) (wp : 0 <= w) (h : cushion g u v w)
    (z : Law) (k : Real) (lo : 1/25 <= k) (hi : k <= 1/24)
    (r : near (1/6000) g k z) : risk g z < g.cutoff := by
  have U : 0 <= (u : Real) := by exact_mod_cast up
  have V : 0 <= (v : Real) := by exact_mod_cast vp
  have W : 0 <= (w : Real) := by exact_mod_cast wp
  have X := mul_le_mul_of_nonneg_left
    (show z.a*((g.none : Real)-g.left-1/24)+z.c*((g.right : Real)-g.both-1/24) <= 1/6000 by
      linarith only [r.1, mul_le_mul_of_nonneg_left hi z.ha, mul_le_mul_of_nonneg_left hi z.hc]) U
  have Y := mul_le_mul_of_nonneg_left
    (show z.a*((g.none : Real)-g.right-1/24)+z.b*((g.left : Real)-g.both-1/24) <= 1/6000 by
      linarith only [r.2.2.1, mul_le_mul_of_nonneg_left hi z.ha, mul_le_mul_of_nonneg_left hi z.hb]) V
  have Z := mul_le_mul_of_nonneg_left
    (show z.c*(1/25-(g.none : Real)+g.right)+z.d*(1/25-(g.left : Real)+g.both) <= 1/6000 by
      linarith only [r.2.2.2, mul_le_mul_of_nonneg_left lo z.hc, mul_le_mul_of_nonneg_left lo z.hd]) W
  have lift {m n : Rat} (lt : m < n) : (m : Real) < n := by exact_mod_cast lt
  have row := mixture z _ _ _ _ _ (lift h.1) (lift h.2.1) (lift h.2.2.1) (lift h.2.2.2)
  push_cast at row
  unfold risk
  linarith only [row,X,Y,Z]


abbrev other (g : Game) :=
  cushion g 0 0 0 \/ cushion g 2 0 0 \/ cushion g 0 2 0 \/
  cushion g 26 0 18 \/ cushion g 2 4 0

theorem protectedRow (g : Game) (h : other g) (z : Law) (k e : Real)
    (lo : 1/25 <= k) (hi : k <= 1/24) (he : e <= 1/6000)
    (r : near e g k z) : risk g z < g.cutoff := by
  rcases h with h|h|h|h|h <;>
    exact margin g _ _ _ (by norm_num) (by norm_num) (by norm_num) h z k lo hi (weaken r he)

def covers (l : List Game) :=
  forall g, Membership.mem l g -> other g

def test : List Game -> Bool
  | [] => true
  | g :: t => decide (other g) && test t

theorem readTest (l : List Game) (ok : test l = true) : covers l := by
  intro g mem
  induction l with
  | nil => simp at mem
  | cons a t ih =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases List.mem_cons.mp mem with
    | inl e => rw [e]; exact ok.1
    | inr hm => exact ih ok.2 hm

theorem cushions :
    covers initial /\ covers (endgame 1 4) /\ covers (endgame 2 10) /\
    covers ((endgame 2 7).erase (lone 2 7)) := by
  refine And.intro (readTest _ ?_) (And.intro (readTest _ ?_)
    (And.intro (readTest _ ?_) (readTest _ ?_)))
  all_goals decide +kernel

def protects (e : Real) (l : List Game) :=
  forall g, Membership.mem l g -> forall k : Real, 1/25 <= k -> k <= 1/24 ->
    forall z, near e g k z -> risk g z < g.cutoff

theorem fromCushion {l : List Game} {e : Real} (he : e <= 1/6000)
    (h : covers l) : protects e l :=
  fun g mem k lo hi z r => protectedRow g (h g mem) z k e lo hi he r

theorem sharp (e : Real) :
    protects e (endgame 2 7) <-> e < limit := by
  constructor
  . intro protects7
    by_contra! large
    cases tieOrBetter e large; rename_i z h
    exact (not_lt.mpr h.2) (protects7 (lone 2 7) (by decide +kernel)
      (1/24) (by norm_num) le_rfl z h.1)
  . intro small g mem k lo hi z r
    by_cases eq : g = lone 2 7
    . subst g
      have h := tightUpper z k e lo hi r
      have t : ((lone 2 7).cutoff : Real) = 7/20 := by norm_num [lone,row]
      rw [t]
      unfold limit at small
      linarith
    . have pick : Membership.mem ((endgame 2 7).erase (lone 2 7)) g :=
        (List.mem_erase_of_ne eq).mpr mem
      exact fromCushion (small.le.trans (by norm_num [limit])) cushions.2.2.2
        g pick k lo hi z r

-- Below the bound seven is minimal. At equality and above, through
-- 1/6000, the least purchase is ten. At all tolerances the exact
-- response witnesses continue to rule out the intervening budgets.
theorem minimumPurchase (e : Real) (lo : 0 <= e) (hi : e <= 1/6000) :
    let opt : Nat := if e < limit then 7 else 10
    protects e (endgame 2 opt) /\ forall b, protects e (endgame 2 b) -> opt <= b := by
  intro opt
  have rulesOut (b : Nat) (mem : Membership.mem (endgame 2 b) (lone 2 b))
      (bad : failure (lone 2 b)) : Not (protects e (endgame 2 b)) := by
    intro ok
    cases witness _ bad (1/24) (by norm_num) le_rfl; rename_i z hz
    have eq := (exactResponse _ _ _).mpr hz.1
    exact not_lt.mpr hz.2 (ok _ mem _ (by norm_num) le_rfl z (weaken eq lo))
  constructor
  . unfold opt
    split
    . exact (sharp e).mpr (by assumption)
    . exact fromCushion hi cushions.2.2.1
  . intro b ok
    have n8 : Not (b = 8) := by
      intro h; subst b
      exact rulesOut _ (by decide +kernel) lowerBudgets.2.2.2.1 ok
    have n9 : Not (b = 9) := by
      intro h; subst b
      exact rulesOut _ (by decide +kernel) lowerBudgets.2.2.2.2 ok
    have sub : 7 <= b := by
      by_contra! hs
      have mem : forall j : Fin 7, Membership.mem (endgame 2 j.val) (lone 2 j.val) :=
        by decide +kernel
      exact rulesOut _ (mem (Fin.mk b hs)) (lowerBudgets.2.2.1 (Fin.mk b hs)) ok
    unfold opt
    split
    . exact sub
    . rename_i h
      have n7 : Not (b = 7) := fun heq => h ((sharp e).mp (by rw [heq] at ok; exact ok))
      omega

end Regret
