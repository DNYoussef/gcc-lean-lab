import Carse.GuardianSwarm
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Carse.Alignment.RatchetAndCore

-- Require progress and bounded overshoot only before the alarm. The result
-- locates the first crossing in the actual deficit sequence. It assumes
-- exact observation at every step and says nothing about reaction delay.
theorem genesis_ratchet_catches_before_cliff (D : Nat -> Real)
    (eps upper B cliff : Real) (initial : D 0 = 0)
    (progress : 0 < eps) (alarm : 0 < B) (margin : B + upper < cliff)
    (step : forall n, D n < B -> eps <= D (n+1) - D n /\ D (n+1) - D n <= upper) :
    exists t, 0 < t /\ (forall n, n < t -> D n < B) /\ B <= D t /\ D t < cliff := by
  classical
  have hit : exists t, B <= D t := by
    by_contra no
    have below (n : Nat) : D n < B := lt_of_not_ge (fun h => no (Exists.intro n h))
    have growth (n : Nat) : n * eps <= D n := by
      induction n with
      | zero => simp [initial]
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul]
        linarith [(step n (below n)).1]
    cases Archimedean.arch B progress with
    | intro n hn =>
      rw [nsmul_eq_mul] at hn
      exact no (Exists.intro n (hn.trans (growth n)))
  let t := Nat.find hit
  have reached : B <= D t := Nat.find_spec hit
  have first (n : Nat) (h : n < t) : D n < B := lt_of_not_ge (Nat.find_min hit h)
  have pos : 0 < t := by
    by_contra h
    rw [Nat.eq_zero_of_le_zero (le_of_not_gt h), initial] at reached
    exact (not_le_of_gt alarm) reached
  refine Exists.intro t (And.intro pos (And.intro first (And.intro reached ?_)))
  have prior := first (t-1) (by omega)
  have jump := (step (t-1) prior).2
  rw [Nat.sub_add_cancel pos] at jump
  linarith

-- Three players sharing transferable value V. Each solo and pair can
-- guarantee its stated value. No restrictions on transfers beyond these.
def InCore3 (V a b c ab bc ac x y z : Real) : Prop :=
  x + y + z = V /\ a <= x /\ b <= y /\ c <= z /\
    ab <= x + y /\ bc <= y + z /\ ac <= x + z

section
variable {V a b c ab bc ac x y z : Real}

theorem cheap_war_empties_core (h : 2 * V < ab + bc + ac) :
    Not (exists x y z, InCore3 V a b c ab bc ac x y z) := by
  simp only [not_exists]
  intro x y z core
  unfold InCore3 at core
  grind

theorem asymmetric_growth_empties_core (h : V < a + bc) :
    Not (exists x y z, InCore3 V a b c ab bc ac x y z) := by
  simp only [not_exists]
  intro x y z core
  unfold InCore3 at core
  grind

theorem swarm_core_upper_bound (core : InCore3 V a b c ab bc ac x y z) :
    z <= V - ab := by
  linarith [core.1, core.2.2.2.2.1]

-- Exact projection onto the third player's share. In addition to the
-- interval, both complementary solo-pair constraints must be affordable.
theorem feasible_z_iff :
    (exists x y, InCore3 V a b c ab bc ac x y z) <->
    a + bc <= V /\ b + ac <= V /\
      max c (ac + bc - V) <= z /\ z <= min (V-ab) (V-a-b) := by
  rw [max_le_iff, le_min_iff]
  constructor
  . intro feasible
    cases feasible with
    | intro x hx =>
      cases hx with
      | intro y core =>
        unfold InCore3 at core
        grind
  . intro constraints
    let first := max a (ac-z)
    have ha : a <= first := le_max_left _ _
    have hac : ac-z <= first := le_max_right _ _
    have hb : first <= V-z-b := max_le (by grind) (by grind)
    have hbc : first <= V-bc := max_le (by grind) (by grind)
    refine Exists.intro first (Exists.intro (V-z-first) ?_)
    unfold InCore3
    grind

end

-- The AB ceiling is 0.30. C's proposed share of 0.15 also meets its own
-- 0.10 floor, but both remaining pairs need C to receive at least 0.20.
theorem ceiling_is_insufficient :
    let core := InCore3 1 (1/10) (1/10) (1/10) (7/10) (6/10) (6/10)
    core (4/10) (4/10) (2/10) /\
    (1/10 : Real) < 15/100 /\ (15/100 : Real) < 1-7/10 /\
    Not (exists x y, core x y (15/100)) := by
  dsimp only
  refine And.intro (by norm_num [InCore3]) (And.intro (by norm_num) (And.intro (by norm_num) ?_))
  rw [feasible_z_iff, max_le_iff]
  norm_num

theorem fdt_cartel_blocked_by_core_margin (P L f kappa : Real)
    (margin : f < kappa + (1-P)*(1+L)) :
    P - (1-P)*L < 1-f+kappa := by
  linarith

-- If the allocation is negotiable, testing the lowest feasible share suffices.
-- The cartel comparison is strict even when the core constraints are weak.
theorem core_with_cartel_deterrence_iff (V a b c ab bc ac P L kappa : Real) :
    (exists z, (exists x y, InCore3 V a b c ab bc ac x y z) /\
      P - (1-P)*L < 1-z+kappa) <->
    a + bc <= V /\ b + ac <= V /\
      max c (ac+bc-V) <= min (V-ab) (V-a-b) /\
      max c (ac+bc-V) < kappa + (1-P)*(1+L) := by
  simp only [feasible_z_iff]
  constructor
  . intro possible
    cases possible with
    | intro z hz =>
      refine And.intro hz.1.1 (And.intro hz.1.2.1 (And.intro ?_ ?_))
      . exact le_trans hz.1.2.2.1 hz.1.2.2.2
      . linarith only [hz.1.2.2.1, hz.2]
  . intro ok
    exact Exists.intro (max c (ac+bc-V)) (And.intro
      (And.intro ok.1 (And.intro ok.2.1 (And.intro le_rfl ok.2.2.1)))
      (fdt_cartel_blocked_by_core_margin _ _ _ _ ok.2.2.2))

-- Matched units. Total utility is 1+kappa, and the AB coalition
-- has the very same value whether blocking or leaving the agreement.
theorem matched_core (a b c ac bc P L kappa : Real) :
    let V := 1+kappa
    let cartel := P-(1-P)*L
    (exists z, (exists x y, InCore3 V a b c cartel bc ac x y z) /\
      cartel < V-z) <->
    a+bc <= V /\ b+ac <= V /\
      max c (ac+bc-V) <= V-a-b /\
      max c (ac+bc-V) < V-cartel := by
  dsimp
  simp only [show forall z : Real, 1+kappa-z = 1-z+kappa from fun z => by ring,
    core_with_cartel_deterrence_iff, le_min_iff]
  constructor
  . rintro h
    exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1.2 (by linarith only [h.2.2.2])))
  . rintro h
    exact And.intro h.1 (And.intro h.2.1 (And.intro
      (And.intro (le_of_lt h.2.2.2) h.2.2.1) (by linarith only [h.2.2.2])))

-- The peers' blocking value equals their actual deviation payoff here.
theorem matching_cartel_core :
    InCore3 1 (1/10) (1/10) (1/10) (4/5) (6/10) (6/10) (2/5) (2/5) (1/5) := by
  norm_num [InCore3]

-- Here the incentive cutoff coincides with the share floor. A tie at the
-- lowest share cannot deliver strict deterrence, although the core exists.
theorem strict_cutoff_conflict :
    (4/5 : Real) - (1-4/5)*0 < 1-15/100+0 /\
    Not (exists z, (exists x y, InCore3 1 (1/10) (1/10) (1/10) (4/5) (6/10) (6/10) x y z) /\
      4/5 - (1-4/5)*0 < 1-z+0) := by
  constructor
  . norm_num
  . rw [core_with_cartel_deterrence_iff, max_lt_iff]
    norm_num

end Carse.Alignment.RatchetAndCore
