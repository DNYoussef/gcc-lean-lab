import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

namespace Carse.Treaty

-- Fix the other players' prescribed behavior. Each player's gains are relative
-- to that profile. Discounted payoffs are normalized by multiplying by 1-d.
structure Game where
  B : Real
  R : Real
  G : Real
  raceGain : Real
  p : Real
  d : Real
  gain_nonneg : 0 <= G
  prob_nonneg : 0 <= p
  prob_le_one : p <= 1
  discount_pos : 0 < d
  discount_lt_one : d < 1

inductive State where
  | treaty
  | race

-- A leaf resumes the prescribed play. Internal nodes may use a different
-- decision after each public signal and may have different remaining depths.
inductive Plan where
  | resume
  | move (deviate : Bool) (clear flagged : Plan)

def baseline (g : Game) : State -> Real
  | .treaty => g.B
  | .race => g.R

noncomputable def stage (g : Game) (x : State) (deviate : Bool) (clear flagged : Real) :=
  let gain := if deviate then (match x with | .treaty => g.G | .race => g.raceGain) else 0
  let chance := if deviate then g.p else 0
  (1-g.d) * (baseline g x + gain) + g.d * ((1-chance)*clear + chance*flagged)

noncomputable def value (g : Game) : Plan -> State -> Real
  | .resume, x => baseline g x
  | .move a clear flagged, x => stage g x a (value g clear x) (value g flagged .race)

def Deters (g : Game) := (1-g.d)*g.G <= g.d*g.p*(g.B-g.R)

-- This comparison is exact for a deviation followed by prescribed play.
theorem treatyTest (g : Game) :
    stage g .treaty true g.B g.R <= g.B <-> Deters g := by
  simp only [stage, baseline, if_true]
  unfold Deters
  constructor <;> intro h <;> linarith only [h]

theorem raceTest (g : Game) :
    stage g .race true g.R g.R <= g.R <-> g.raceGain <= 0 := by
  have positive : 0 < 1-g.d := sub_pos.mpr g.discount_lt_one
  have eq : stage g .race true g.R g.R - g.R = (1-g.d)*g.raceGain := by
    simp [stage, baseline]
    ring
  constructor
  . intro h
    exact nonpos_of_mul_nonpos_right (eq.ge.trans (sub_nonpos.mpr h)) positive
  . intro h
    exact sub_nonpos.mp (eq.le.trans (mul_nonpos_of_nonneg_of_nonpos positive.le h))

theorem follows (g : Game) (x : State) :
    stage g x false (baseline g x) g.R = baseline g x := by
  simp [stage]
  ring

theorem stageMono (g : Game) (x : State) (a : Bool) {u v s t : Real}
    (hu : u <= s) (hv : v <= t) : stage g x a u v <= stage g x a s t := by
  let q := if a then g.p else 0
  have hq : 0 <= q := by cases a <;> simp [q, g.prob_nonneg]
  have top : q <= 1 := by cases a <;> simp [q, g.prob_le_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr top))
                (mul_le_mul_of_nonneg_left hv hq)) g.discount_pos.le) _

theorem finiteBound (g : Game) (det : Deters g) (credible : g.raceGain <= 0)
    (tree : Plan) (x : State) : value g tree x <= baseline g x := by
  induction tree generalizing x with
  | resume => exact le_rfl
  | move a clear flagged ih jh =>
    apply (stageMono g x a (ih x) (jh .race)).trans
    cases a with
    | false => exact (follows g x).le
    | true =>
      cases x with
      | treaty => exact (treatyTest g).mpr det
      | race => exact (raceTest g).mpr credible

theorem finiteCriterion (g : Game) :
    (forall tree x, value g tree x <= baseline g x) <->
      Deters g /\ g.raceGain <= 0 := by
  constructor
  . intro h
    exact And.intro ((treatyTest g).mp (h (.move true .resume .resume) .treaty))
      ((raceTest g).mp (h (.move true .resume .resume) .race))
  . intro h
    exact finiteBound g h.1 h.2

theorem allPlayers {Player : Type} (game : Player -> Game) :
    (forall i tree x, value (game i) tree x <= baseline (game i) x) <->
      forall i, Deters (game i) /\ (game i).raceGain <= 0 := by
  constructor
  . exact fun h i => (finiteCriterion (game i)).mp (h i)
  . exact fun h i => (finiteCriterion (game i)).mpr (h i)

theorem impossible (g : Game) (gain : 0 < g.G) (weak : g.B <= g.R) : Not (Deters g) := by
  have pos := mul_pos (sub_pos.mpr g.discount_lt_one) gain
  have neg := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg g.discount_pos.le g.prob_nonneg)
    (sub_nonpos.mpr weak)
  exact fun h => (not_le_of_gt pos) (le_trans h neg)

theorem unobserved (g : Game) (gain : 0 < g.G) (noSignal : g.p = 0) : Not (Deters g) := by
  have pos := mul_pos (sub_pos.mpr g.discount_lt_one) gain
  simpa [Deters, noSignal] using (not_le_of_gt pos)

-- If the difference from a depth-n truncation is bounded by M*d^n, the
-- finite deviation proof passes to its infinite expected discounted payoff.
theorem infiniteBound (g : Game) (det : Deters g) (credible : g.raceGain <= 0)
    (x : State) (truncate : Nat -> Plan) (payoff M : Real)
    (tail : forall n, abs (payoff - value g (truncate n) x) <= M*g.d^n) :
    payoff <= baseline g x := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one g.discount_pos.le g.discount_lt_one
  have endlim : Filter.Tendsto (fun n : Nat => baseline g x + M*g.d^n)
      Filter.atTop (nhds (baseline g x)) := by
    simpa using (tendsto_const_nhds (x := baseline g x)).add
      ((tendsto_const_nhds (x := M)).mul lim)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds endlim
  intro n
  have err := (le_abs_self _).trans (tail n)
  linarith [finiteBound g det credible (truncate n) x]

end Carse.Treaty
