import Participation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
noncomputable section
namespace Flexible
open MeasureTheory Filter

/- A responder pays a fraction of the cost proportional to the delivered
   capacity. The bidder in the critical history has power 28. -/
def loss (d m x : Real) : Real := 28/(d+x) + m*x

-- A comparison that retains ties, crucial at the menu boundary.
lemma difference (d m x z : Real) (x0 : 0 < d+x) (z0 : 0 < d+z) :
    (loss d m z - loss d m x)*((d+x)*(d+z)) =
      (m*(d+x)*(d+z)-28)*(z-x) := by
  unfold loss
  field_simp
  ring

theorem cheaper (d m x z : Real) (x0 : 0 < d+x) (z0 : 0 < d+z)
    (lt : x < z) (h : m*(d+x)*(d+z) < 28) :
    loss d m z < loss d m x := by
  by_contra! bad
  have a := mul_nonneg (sub_nonneg.mpr bad) (mul_pos x0 z0).le
  rw [difference _ _ _ _ x0 z0] at a
  exact (not_lt.mpr a) (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr lt))

theorem dearer (d m x z : Real) (x0 : 0 < d+x) (z0 : 0 < d+z)
    (lt : x < z) (h : 28 < m*(d+x)*(d+z)) :
    loss d m x < loss d m z := by
  by_contra! bad
  have a := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (mul_pos x0 z0).le
  rw [difference _ _ _ _ x0 z0] at a
  exact (not_lt.mpr a) (mul_pos (sub_pos.mpr h) (sub_pos.mpr lt))

structure Menu where
  choices : Set Real
  zero : Membership.mem choices 0
  full : Membership.mem choices 9
  bounds : forall x, Membership.mem choices x -> 0 <= x /\ x <= 9
  compact : IsCompact choices

def best (M : Menu) (d c x : Real) : Prop :=
  Membership.mem M.choices x /\ forall z, Membership.mem M.choices z ->
    loss d (c/9) x <= loss d (c/9) z

theorem optimum (M : Menu) (d c : Real) (d0 : 0 < d) :
    exists x, best M d c x := by
  have cont : ContinuousOn (loss d (c/9)) M.choices := by
    unfold loss
    refine ContinuousOn.add (continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_)
      (continuousOn_const.mul continuousOn_id)
    intro x hx
    exact ne_of_gt (add_pos_of_pos_of_nonneg d0 (M.bounds x hx).1)
  have hmin := M.compact.exists_isMinOn (Exists.intro 0 M.zero) cont
  cases hmin
  rename_i x hx
  exact Exists.intro x (And.intro hx.1 (fun _ hz => hx.2 hz))

def held {W : Type*} [MeasurableSpace W] (P : Measure W) (act alt : W -> Real) :=
  Integrable act P /\ Integrable alt P /\ integral P act <= integral P alt

lemma fixed {W : Type*} [MeasurableSpace W] {P : Measure W} {act alt : W -> Real}
    (h : held P act alt) (h' : EventuallyLE (ae P) alt act) :
    EventuallyEq (ae P) alt act :=
  (integral_eq_iff_of_ae_le h.2.1 h.1 h').mp
    (le_antisymm (integral_mono_ae h.2.1 h.1 h') h.2.2)

theorem noSmallHelper (d c x y : Real) (hd : 68 <= d) (hc : 1/25 <= c)
    (hx : 0 <= x) (hy : 0 < y) : loss (d+x) (c/6) 0 < loss (d+x) (c/6) y := by
  apply dearer _ _ _ _ (by linarith) (by linarith) hy
  have a : (1/25/6 : Real)*68 <= c/6*(d+x+0) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have b : (1/25/6 : Real)*68*68 <= c/6*(d+x+0)*(d+x+y) :=
    mul_le_mul a (by linarith) (by norm_num) (by linarith)
  linarith

-- Enough fixed deviations to cover all coarse correlated responses,
-- including measures with no atoms. No conditional deviations are used.
theorem supported {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (M : Menu) (d c : Real) (x y : W -> Real) (hd : 68 <= d) (hc : 1/25 <= c)
    (hx : forall w, Membership.mem M.choices (x w)) (hy : forall w, 0 <= y w)
    (bc : forall z, Membership.mem M.choices z ->
      held P (fun w => loss (d+y w) (c/9) (x w)) (fun w => loss (d+y w) (c/9) z))
    (cc : held P (fun w => loss (d+x w) (c/6) (y w))
      (fun w => loss (d+x w) (c/6) 0)) :
    Filter.Eventually (fun w => y w = 0 /\ best M d c (x w)) (ae P) := by
  have sep (w : W) := noSmallHelper d c _ (y w) hd hc (M.bounds _ (hx w)).1
  have first := fixed cc (Eventually.of_forall (fun w => by
    rcases (hy w).eq_or_lt with eq|lt
    . dsimp
      rw [eq]
    . exact (sep w lt).le))
  have zero : Filter.Eventually (fun w => y w = 0) (ae P) := by
    apply first.mono
    intro w hw
    exact (hy w).eq_or_lt.elim Eq.symm (fun lt => False.elim ((sep w lt).ne hw))
  cases optimum M d c (by linarith)
  rename_i z hz
  have second := fixed (bc z hz.1) (zero.mono (fun w hw => by
    dsimp
    rw [hw,add_zero]
    exact hz.2 _ (hx w)))
  apply (zero.and second).mono
  intro w hw
  have h := hw.2
  change loss (d+y w) (c/9) z = loss (d+y w) (c/9) (x w) at h
  rw [hw.1,add_zero] at h
  exact And.intro hw.1 (And.intro (hx w) (fun _ ha => h.ge.trans (hz.2 _ ha)))
-- The support of the cheaper response recedes as its price increases.
theorem demand (M : Menu) (d c c' x z : Real) (lower : c < c')
    (left : best M d c x) (right : best M d c' z) : z <= x := by
  have a := left.2 z right.1
  have b := right.2 x left.1
  unfold loss at a b
  by_contra! bad
  linarith only [a,b,mul_pos (sub_pos.mpr lower) (sub_pos.mpr bad)]

def clears (M : Menu) :=
  forall x, best M 72 (1/24) x -> 8 < x

theorem allCosts (M : Menu) : clears M <->
    forall c, 1/25 <= c -> c <= 1/24 -> forall x, best M 72 c x -> 8 < x := by
  constructor
  . intro h c _ hi x hx
    rcases hi.eq_or_lt with e|lt
    . rw [e] at hx
      exact h x hx
    . cases optimum M 72 (1/24) (by norm_num)
      rename_i z hz
      exact lt_of_lt_of_le (h z hz) (demand M 72 _ _ _ _ lt hx hz)
  . intro h
    exact h (1/24) (by norm_num) le_rfl

theorem obstruction (M : Menu) (d c t : Real) (hd : 68 <= d) (hc : 0 < c)
    (ht : Membership.mem M.choices t) (small : d+t <= 80)
    (price : 28 <= c/9*(d+t)*80) :
    forall x, best M d c x -> d+x <= 80 := by
  intro x hx
  by_contra! large
  have ht0 := (M.bounds t ht).1
  have hp : 0 < c/9*(d+t) := mul_pos (by linarith) (by linarith)
  exact (not_lt.mpr (hx.2 t ht)) (dearer d (c/9) t x
    (by linarith) (by linarith) (by linarith)
    (lt_of_le_of_lt price (mul_lt_mul_of_pos_left large hp)))

theorem eightOrNine (M : Menu) (d x : Real) (hd : 76 <= d) (hi : d <= 80)
    (hx : best M d (1/24) x) : d+x <= 80 :=
  obstruction M d (1/24) 0 (by linarith) (by norm_num) M.zero
    (by linarith) (by linarith) x hx

theorem middle (M : Menu) (t : Real) (ht : Membership.mem M.choices t)
    (lo : 18/5 <= t) (hi : t <= 8) : Not (clears M) := by
  intro h
  cases optimum M 72 (1/24) (by norm_num)
  rename_i x hx
  have hf := obstruction M 72 (1/24) t (by norm_num) (by norm_num)
    ht (by linarith) (by linarith) x hx
  linarith [h x hx]

theorem oneNewOffer (M : Menu) (q : Real) (hq : Membership.mem M.choices q)
    (unique : forall t, Membership.mem M.choices t -> t = 0 \/ t = 9 \/ t = q) :
    clears M <-> q < 8/3 \/ 8 < q := by
  have qb := M.bounds _ hq
  constructor
  . intro h
    by_contra! bad
    cases optimum M 72 (1/24) (by norm_num)
    rename_i t ht
    have large := h _ ht
    have eq : t = 9 := by rcases unique t ht.1 with e|e|e <;> linarith [bad.2]
    rw [eq] at ht
    -- Equality at the lower endpoint still admits q itself.
    have le : loss 72 (1/24/9) q <= loss 72 (1/24/9) 9 := by
      by_contra! b
      have z := difference 72 (1/24/9) q 9 (by linarith [qb.1]) (by norm_num)
      have lhs := mul_neg_of_neg_of_pos (sub_neg.mpr b)
        (show 0 < (72+q)*(72+9) by nlinarith [qb.1])
      have rhs := mul_nonneg
        (show 0 <= 1/24/9*(72+q)*(72+9)-28 by linarith [bad.1])
        (show 0 <= 9-q from sub_nonneg.mpr qb.2)
      linarith only [z,lhs,rhs]
    exact (not_lt.mpr bad.2) (h q (And.intro hq (fun z hz => le.trans (ht.2 z hz))))
  . intro h t ht
    by_contra! bad
    have small : t < 8/3 := by
      rcases unique _ ht.1 with e|e|e <;> rcases h with h|h <;> linarith
    have lt := cheaper 72 (1/24/9) t 9 (by linarith [(M.bounds t ht.1).1])
      (by norm_num) (by linarith) (by linarith)
    exact (not_lt.mpr (ht.2 _ M.full)) lt

-- When either of the two responders also migrated, one always
-- wants to supply all capacity. This uses the common bound on total power.
theorem strong (d x y cap other c : Real)
    (hd : d = 72) (hx : 0 <= x) (lt : x < cap)
    (hy : 0 <= y) (hy' : y <= other)
    (hc : c <= 1/24)
    (shape : (cap = 19 /\ other = 14) \/ (cap = 14 /\ other = 9)) :
    loss (d+y) (c/cap) cap < loss (d+y) (c/cap) x := by
  apply cheaper _ _ _ _ (by linarith) (by linarith) lt
  have h : 0 < cap := by linarith
  have z : 0 <= d+other+cap := by linarith
  apply lt_of_le_of_lt (mul_le_mul
    (mul_le_mul (div_le_div_of_nonneg_right hc h.le)
      (show d+y+x <= d+other+cap by linarith)
      (by linarith) (div_nonneg (by norm_num) h.le))
    (show d+y+cap <= d+other+cap by linarith) (by linarith)
    (mul_nonneg (div_nonneg (by norm_num) h.le) z))
  rcases shape with a|a <;> rw [hd,a.1,a.2] <;> norm_num

-- Strict pointwise preference for the full response forces it with
-- probability one even when the two contributions can be correlated.
theorem maximum {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (x y : W -> Real) (cap other c : Real)
    (hx : forall w, 0 <= x w /\ x w <= cap)
    (hy : forall w, 0 <= y w /\ y w <= other)
    (hc : c <= 1/24)
    (shape : (cap = 19 /\ other = 14) \/ (cap = 14 /\ other = 9))
    (dev : held P (fun w => loss (72+y w) (c/cap) (x w))
      (fun w => loss (72+y w) (c/cap) cap)) :
    Filter.Eventually (fun w => x w = cap) (ae P) := by
  have sep (w : W) := strong 72 (x w) (y w) cap other c rfl (hx w).1
  have first := fixed dev (Eventually.of_forall (fun w => by
    rcases (hx w).2.eq_or_lt with eq|lt
    . dsimp
      rw [eq]
    . exact (sep w lt (hy w).1 (hy w).2 hc shape).le))
  apply first.mono
  intro w hw
  exact (hx w).2.eq_or_lt.elim id (fun lt =>
    False.elim ((sep w lt (hy w).1 (hy w).2 hc shape).ne hw))

theorem above {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (s : W -> Real) (ok : Integrable (fun w => 28/(s w)) P)
    (high : Filter.Eventually (fun w => 80 < s w) (ae P)) :
    integral P (fun w => 28/(s w)) < 7/20 := by
  have bound : Filter.Eventually (fun w => (28:Real)/(s w) < 7/20) (ae P) := by
    apply high.mono
    intro w h
    have pos : 0 < s w := by linarith
    field_simp
    linarith
  by_contra! bad
  have dev : held P (fun _ => 7/20) (fun w => 28/(s w)) :=
    And.intro (integrable_const _) (And.intro ok (by simpa using bad))
  have eq := fixed dev (bound.mono (fun _ ha => ha.le))
  cases (bound.and eq).exists
  rename_i w hw
  exact hw.1.ne hw.2

-- Sharp for any closed subset of [0,9] containing 0 and 9.
-- All coarse correlated responses clear precisely when every optimum
-- at the upper price gives the bidder a strictly subcritical chance.
theorem allLaws (M : Menu) (test : clears M)
    {W : Type*} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (c : Real) (x y : W -> Real) (lo : 1/25 <= c) (hi : c <= 1/24)
    (hx : forall w, Membership.mem M.choices (x w)) (hy : forall w, 0 <= y w)
    (bc : forall z, Membership.mem M.choices z ->
      held P (fun w => loss (72+y w) (c/9) (x w)) (fun w => loss (72+y w) (c/9) z))
    (cc : held P (fun w => loss (72+x w) (c/6) (y w))
      (fun w => loss (72+x w) (c/6) 0))
    (ok : Integrable (fun w => 28/(72+x w+y w)) P) :
    integral P (fun w => 28/(72+x w+y w)) < 7/20 := by
  apply above P (fun w => 72+x w+y w) ok
  apply (supported P M 72 c x y (by norm_num) lo hx hy bc cc).mono
  intro w hw
  have h := (allCosts M).mp test c lo hi (x w) hw.2
  linarith [hy w]

-- Conversely a minimizing offer at most eight and C supplying zero
-- form a pure continuation, so no distributional existence is assumed.
theorem fails (M : Menu) (bad : Not (clears M)) :
    exists x, best M 72 (1/24) x /\ 7/20 <= 28/(72+x) /\
      forall y : Real, 0 < y -> loss (72+x) (1/24/6) 0 < loss (72+x) (1/24/6) y := by
  unfold clears at bad
  simp only [not_forall, not_lt] at bad
  cases bad
  rename_i x hx
  have hx0 := (M.bounds _ hx.1.1).1
  refine Exists.intro x (And.intro hx.1 (And.intro ?_
    (fun y hy => noSmallHelper 72 (1/24) x y (by norm_num) (by norm_num) hx0 hy)))
  have pos : 0 < 72+x := by linarith
  field_simp
  linarith [hx.2]

-- Every equal grid of at least two divisions contains a point in
-- [4.5,6]. For odd n use the first offer above half.
theorem grid (M : Menu) (n : Nat) (hn : 2 <= n)
    (offers : forall k : Nat, k <= n ->
      Membership.mem M.choices (9*(k:Real)/(n:Real))) : Not (clears M) := by
  let k := (n+1)/2
  have h1 : (n:Real) <= 2*(k:Real) := by
    exact_mod_cast (show n <= 2*k by unfold k; omega)
  have h2 : 3*(k:Real) <= 2*(n:Real) := by
    exact_mod_cast (show 3*k <= 2*n by unfold k; omega)
  have pos : 0 < (n:Real) := by exact_mod_cast (show 0 < n by omega)
  apply middle _ _ (offers k (by unfold k; omega)) <;> field_simp <;> linarith

-- At seven only the four bids by A after migrating and four by B after
-- migrating require responders. B is the only player with extra choices.
-- B's own bids still use the old binary response certificates.
open Participation

def relevantSeven : List Game :=
  [false,true].flatMap fun i => [false,true].flatMap fun j =>
    [row 16 34 7 28 (if i then 19 else 9) (if j then 14 else 6) 32 1,
     row 16 34 7 19 (if i then 28 else 12) (if j then 14 else 6) 23 1]

set_option maxHeartbeats 1000000

theorem noHelp : (endgame 2 10).all (fun g => decide (g.none < g.cutoff)) = true /\
    let need := (endgame 2 7).filter (fun g => decide (g.cutoff <= g.none))
    need.length = 8 /\ need.all (fun g => relevantSeven.contains g) = true /\
    relevantSeven.all (fun g => need.contains g) = true := by
  decide +kernel

end Flexible

