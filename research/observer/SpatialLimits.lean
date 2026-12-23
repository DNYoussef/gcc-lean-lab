import CurvatureTest
import MetricRecovery
import PlanarCost
import EnergyCost
import EntangledCut

/-! The planar lower bound needs only a count on each separating cut.
Here the count comes from a one-way no-signalling decoding experiment.
All slot endpoints are fixed. Plan.bit is unused in the assisted case. -/
set_option autoImplicit false
noncomputable section
namespace Observer.SpatialLimits
open Fuller.Belief CausalCost EntangledCut PlanarCost

variable {V : Type} {n m : Nat}

/-- Under a uniform prior on all n-bit answers, success strictly above
one half forces a classical transcript of at least n fixed bits. -/
theorem majority {T : Type} [Fintype T] (c : Code (Packet n) T)
    (good : (2:Real)^n < 2 * Finset.univ.sum c.success)
    {k : Nat} (size : Fintype.card T <= 2^k) : n <= k := by
  have cap : (Fintype.card T : Real) <= (2:Real)^k := by exact_mod_cast size
  by_contra! small
  have b : (2:Real)^(k+1) <= 2^n := by
    gcongr <;> norm_num
    omega
  rw [pow_succ] at b
  linarith only [b, good, cap, success_bound c]

variable (P : Plan V n m)

/-- The side S lacks the source. One forward classical transcript is
available on the entering slots. This hypothesis must be justified for
each cut. No reduction of arbitrary interactive quantum protocols is assumed. -/
def Assisted (S : V -> Prop) [DecidablePred S] : Prop :=
  let entering := Finset.univ.filter fun i => Not (S (P.tx i)) /\ S (P.rx i)
  Exists fun c : Code (Packet n) (entering -> Bool) =>
    (2:Real)^n < 2 * Finset.univ.sum c.success

/-- Separate codes can be chosen afresh on each side. The existence
test is therefore exactly a count of entering slots. -/
theorem assisted_iff (S : V -> Prop) [DecidablePred S] :
    Assisted P S <->
      n <= (Finset.univ.filter fun i => Not (S (P.tx i)) /\ S (P.rx i)).card := by
  let slots := Finset.univ.filter fun i => Not (S (P.tx i)) /\ S (P.rx i)
  constructor
  . intro h
    cases h
    rename_i c good
    apply majority c good
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  intro size
  have cap : Fintype.card (Packet n) <= Fintype.card (slots -> Bool) := by
    simp only [Packet, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) size
  cases possible_iff.mpr cap
  rename_i c perfect
  refine Exists.intro c ?_
  unfold Code.Perfect at perfect
  simp only [perfect, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Packet, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  linarith [pow_pos (by norm_num : (0:Real) < 2) n]

theorem entering_bound (S : V -> Prop) [DecidablePred S] (h : Assisted P S)
    (C : Fin m -> Prop) [DecidablePred C]
    (inc : forall i, Not (S (P.tx i)) -> S (P.rx i) -> C i) :
    (n : Real) <= Finset.univ.sum (fun i => if C i then (1:Real) else 0) := by
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply ((assisted_iff P S).mp h).trans
  apply Finset.card_le_card
  intro i hi
  have e := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) (inc i e.1 e.2))

/-- Assume every source-free region with a reader admits a one-way
no-signalling experiment on its entering transcript. The planar
half-perimeter bound then follows. -/
theorem assisted_perimeter (z : V -> Complex) (s : Finset V) (hs : s.Nonempty)
    (ok : forall (S : V -> Prop) [DecidablePred S], Not (S P.src) ->
      forall v, Membership.mem s v -> S v -> Assisted P S) :
    perimeter z s hs / 2 * n <= cost P (fun a b => dist (z a) (z b)) := by
  classical
  apply perimeter_of_projection P z s hs
  intro p u v hu hv order
  apply projection_of_cut P p _ order
  intro S su sv C _ forward back
  by_cases src : S P.src
  . apply entering_bound P (fun x => Not (S x))
      (ok _ (not_not.mpr src) v hv sv) C
    exact fun i x y => forward i (not_not.mp x) y
  exact entering_bound P S (ok S src u hu su) C back

/-- The relay sends before receiving. Every cut to reader 2 has
enough slots, but no local choice of message functions can deliver. -/
theorem reversed_order (bits : Packet 1 -> Fin 2 -> Bool) :
    let Q : Plan (Fin 3) 1 2 := Plan.mk 0 ![1,0] ![2,1] bits
    (forall (S : Fin 3 -> Prop) [DecidablePred S], Not (S 0) -> S 2 -> Assisted Q S) /\
      (Local Q -> Not (Reads Q 2)) := by
  intro Q
  constructor
  . intro S inst outside inside
    apply (assisted_iff Q S).mpr
    apply Finset.card_pos.mpr
    by_cases mid : S 1
    . exact Exists.intro 1 (Finset.mem_filter.mpr
        (And.intro (Finset.mem_univ _) (And.intro outside mid)))
    exact Exists.intro 0 (Finset.mem_filter.mpr
      (And.intro (Finset.mem_univ _) (And.intro mid inside)))
  . intro h read
    have eq := read.resolve_left (by decide : Ne (2 : Fin 3) 0)
    have same : (fun _ : Fin 1 => false) = (fun _ => true) := by
      apply eq
      intro i hi
      fin_cases i
      . exact h 0 _ _ (by decide : Ne (1 : Fin 3) 0) (fun j lt => by omega)
      exact absurd hi (by decide : Ne (1 : Fin 3) 2)
    exact Bool.false_ne_true (congrFun same 0)

open Discovery.Entropy

/-- Convert any proved distance bill into a heat floor under a calibrated
electrical model. Each slot uses a separate pulse of duration t. On each
active link the resistance is at least rho times its length, and the
absolute voltage drop is at least I times the effective resistance.
This is a current margin in a two-terminal Ohmic experiment. It does
not follow from a fixed voltage margin or from locality. -/
theorem heat_of_cost {E : Type} [Fintype E] {a b : E -> V} {w : E -> Real}
    (hw : forall e, 0 <= w e) (volts : Fin m -> V -> Real)
    (z : V -> Complex) {t I rho bill : Real}
    (ht : 0 < t) (hI : 0 < I) (hr : 0 < rho)
    (low : bill <= cost P (fun x y => dist (z x) (z y)))
    (pulse : forall i, Ne (P.tx i) (P.rx i) ->
      Linked a b w (P.tx i) (P.rx i) /\
      rho * dist (z (P.tx i)) (z (P.rx i)) <= resistance a b w (P.tx i) (P.rx i) /\
      I * resistance a b w (P.tx i) (P.rx i) <= |volts i (P.tx i) - volts i (P.rx i)|) :
    t * (I^2 * rho) * bill <=
      Finset.univ.sum (fun i => t * Discovery.Entropy.energy a b w (volts i)) := by
  apply (mul_le_mul_of_nonneg_left low
    (mul_nonneg ht.le (mul_nonneg (sq_nonneg I) hr.le))).trans
  unfold cost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases same : P.tx i = P.rx i
  . simp only [same, dist_self, mul_zero]
    exact mul_nonneg ht.le (energy_nonneg a b hw _)
  have x := pulse i same
  have spec := resistance_spec hw x.1 same
  have ctrl := ((spec.2 _).mpr le_rfl) (volts i)
  have pulse_sq := sq_le_sq.mpr
    ((abs_of_nonneg (mul_nonneg hI.le spec.1.le)).le.trans x.2.2)
  have bound := pulse_sq.trans ctrl
  rw [mul_pow, pow_two (resistance _ _ _ _ _), <- mul_assoc, mul_comm (resistance _ _ _ _ _)
    (Discovery.Entropy.energy _ _ _ _)] at bound
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left x.2.1 (sq_nonneg I)).trans
      (le_of_mul_le_mul_right bound spec.1)) ht.le

section Inverse
open CurvatureTest

/-- Each directed timestamp has its own bounded error. Timestamps
include the difference of clock origins, measured in travel-time units. -/
def Within (T D : Site -> Site -> Real) (b : Site -> Real) (e : Real) : Prop :=
  forall i j, |T i j - (D i j + b j - b i)| <= e

theorem round_trip {T D : Site -> Site -> Real} {b : Site -> Real} {e : Real}
    (symm : forall i j, D i j = D j i) (h : Within T D b e) (i j : Site) :
    |MetricRecovery.radar T i j - D i j| <= e := by
  have a := abs_le.mp (h i j)
  have c := abs_le.mp (h j i)
  unfold MetricRecovery.radar
  apply abs_le.mpr
  constructor <;> linarith [symm i j]

/-- Compare two competing explanations of the same full record. The
clock origins may differ even between explanations. -/
theorem timing_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
    {T : Site -> Site -> Real} {x y : Site -> Real} {a b : Real}
    (p : Site -> E) (cycle : Within T route x a)
    (flat : Within T (fun i j => dist (p i) (p j)) y b) :
    tolerance <= a + b := by
  apply obstruction (p := p)
  intro i j
  have r := round_trip (fun u v => by
    unfold route
    rw [abs_sub_comm (bit u.1), abs_sub_comm (bit u.2)]) cycle i j
  have f := round_trip (fun u v => dist_comm (p u) (p v)) flat i j
  rw [abs_sub_comm]
  exact (abs_sub_le (route i j) (MetricRecovery.radar T i j) (dist (p i) (p j))).trans
    (add_le_add ((abs_sub_comm _ _).le.trans r) f)

/-- The factor of two is sharp. The midpoint record can itself have
arbitrary common clock offsets. -/
theorem common_record (e : Real) (x : Site -> Real) :
    (Exists fun T => Exists fun p : Site -> Plane =>
      Within T route x e /\ Within T (fun i j => dist (p i) (p j)) x e) <->
      tolerance/2 <= e := by
  constructor
  . intro h
    cases h
    rename_i T h
    cases h
    rename_i p h
    linarith [timing_gap p h.1 h.2]
  intro h
  let p := square (1+tolerance)
  let T := fun i j => (route i j + dist (p i) (p j))/2 + x j - x i
  refine Exists.intro T (Exists.intro p (And.intro ?_ ?_))
  all_goals
    intro i j
    have d : |dist (p i) (p j) - route i j| <= tolerance := sharp i j
    unfold T
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp d]

end Inverse
end Observer.SpatialLimits
