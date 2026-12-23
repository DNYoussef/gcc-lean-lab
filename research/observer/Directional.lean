import Arrivals
import Calibration
import StateSpace
import Gain

/-! Resolution of all pairs at a prescribed separation. Each report is a
calibrated expectation or contraction, not a single random outcome.
Distances use the given parameter scales. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Directional
open Finset Observer.Arrivals Observer.Gravity QuantumInfo.Born Fuller.Gain
variable {I : Type} [DecidableEq I]

def clears (s : Finset I) (x z err : I -> Real) (e t : Nat) (a b : Real) : Prop :=
  e + 2*t < (s.filter (fun i => 2*err i < abs (a*x i + b*z i))).card

/-- Test only a circle, even for an unbounded parameter space. -/
def covers (s : Finset I) (x z err : I -> Real) (e t : Nat) (d : Real) : Prop :=
  forall a b : Real, a^2+b^2 = d^2 -> clears s x z err e t a b

omit [DecidableEq I] in
theorem outward {s : Finset I} {x z err : I -> Real} {e t : Nat} {d : Real}
    (h : covers s x z err e t d) (hd : 0 < d) {a b : Real} (far : d^2 <= a^2+b^2) :
    clears s x z err e t a b := by
  let r := Real.sqrt (a^2+b^2)
  have rs : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have dr : d <= r := by nlinarith [show 0 <= r from Real.sqrt_nonneg _]
  have pos := hd.trans_le dr
  have eq : (d/r*a)^2+(d/r*b)^2 = d^2 := by
    rw [mul_pow,mul_pow,<- mul_add,<- rs,div_pow,div_mul_eq_mul_div]
    field_simp
  apply lt_of_lt_of_le (h _ _ eq)
  apply card_le_card
  intro i hi
  have k := mem_filter.mp hi
  refine mem_filter.mpr (And.intro k.1 (lt_of_lt_of_le k.2 ?_))
  rw [mul_assoc,mul_assoc,<- mul_add,abs_mul,abs_of_pos (div_pos hd pos)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).mpr dr)

theorem test (s : Finset I) (x z err : I -> Real) (e t : Nat)
    (he : forall i, 0 <= err i) (a b : Real) (u v : I -> Real)
    (diff : forall i, u i - v i = a*x i + b*z i) :
    Not (ambiguous s u v err e t) <-> clears s x z err e t a b := by
  rw [threshold _ _ _ _ _ _ he,not_le]
  simp only [clears,separated,diff]

/-- Both the coupling and the metric offset may vary. This is a
fixed-source algebraic model, with no metric realizability assumption. -/
def gravity {P : Type} (s : Finset I) (T : P -> SymForm) (f : I -> Setting P)
    (err : I -> Real) (e t : Nat) (d : Real) : Prop :=
  forall R S k L j M, Solves R T k L -> Solves S T j M ->
    d^2 <= (k-j)^2+(L-M)^2 ->
    Not (ambiguous s (fun i => readAt R (f i)) (fun i => readAt S (f i)) err e t)

theorem gravity_iff {P : Type} (s : Finset I) (T : P -> SymForm) (f : I -> Setting P)
    (err : I -> Real) (e t : Nat) (he : forall i, 0 <= err i) {d : Real} (hd : 0 < d) :
    gravity s T f err e t d <->
    covers s (fun i => sourceAt T (f i)) (fun i => weight (f i)) err e t d := by
  have link (R S k L j M) (h : Solves R T k L) (g : Solves S T j M) :=
    test s (fun i => sourceAt T (f i)) (fun i => weight (f i)) err e t he
      (k-j) (L-M) (fun i => readAt R (f i)) (fun i => readAt S (f i))
      (by intro i; dsimp only; rw [reading h,reading g]; ring)
  constructor
  . intro good a b eq
    apply Exists.elim (realize T a b)
    intro R h
    apply Exists.elim (realize T 0 0)
    intro S g
    simpa only [sub_zero] using (link R S a b 0 0 h g).mp
      (good R S a b 0 0 h g (by simpa only [sub_zero] using eq.ge))
  intro good R S k L j M h g far
  exact (link R S k L j M h g).mpr (outward good hd far)

/-- Separation is Euclidean distance between the two axial probabilities.
On the real trace-one disk this distance is at most one. -/
def quantum (s : Finset I) (x z err : I -> Real) (e t : Nat) (d : Real) : Prop :=
  forall p q, Assignment p -> Assignment q ->
    d^2 <= (p 1 0 - q 1 0)^2 + (p 0 1 - q 0 1)^2 ->
    Not (ambiguous s (fun i => p (x i) (z i)) (fun i => q (x i) (z i)) err e t)

theorem quantum_iff (s : Finset I) (x z err : I -> Real) (e t : Nat)
    (physical : forall i, disk (x i) (z i)) (he : forall i, 0 <= err i)
    {d : Real} (hd : 0 < d) (limit : d <= 1) :
    quantum s x z err e t d <-> covers s x z err e t d := by
  constructor
  . intro good a b eq
    have h : disk a b := by unfold disk; nlinarith
    have g : disk (-a) (-b) := by simpa [disk] using h
    have h1 := predict_assignment a b h
    have h2 := predict_assignment (-a) (-b) g
    refine (test s x z err e t he a b (fun i => predict a b (x i) (z i))
      (fun i => predict (-a) (-b) (x i) (z i)) (by intro i; unfold predict; ring)).mp ?_
    apply good _ _ h1 h2
    unfold predict
    linarith only [eq]
  intro good p q hp hq far
  apply (test s x z err e t he (p 1 0-q 1 0) (p 0 1-q 0 1)
    (fun i => p (x i) (z i)) (fun i => q (x i) (z i)) ?_).mpr (outward good hd far)
  intro i
  dsimp only
  rw [affine p hp _ _ (physical i),affine q hq _ _ (physical i)]
  ring

open scoped Classical

/-- Even after either probability is perturbed within its closed
error bar, the proposed binary test has strictly positive expected gain.
In this test and `informative_iff` the interpretation as an error
radius requires nonnegative r. With negative r the test is vacuous. -/
def informative (prior x y r : Real) : Prop :=
  forall u v : Real, 0 <= u -> u <= 1 -> 0 <= v -> v <= 1 ->
    abs (u-x) <= r -> abs (v-y) <= r -> 0 < gain prior u v

theorem informative_iff {p x y r : Real} (hp : 0 < p) (hq : p < 1)
    (hx : 0 <= x) (hu : x <= 1) (hy : 0 <= y) (hv : y <= 1) :
    informative p x y r <-> 2*r < abs (x-y) := by
  constructor
  . intro safe
    by_contra! close
    let m := (x+y)/2
    have lo : 0 <= m := by unfold m; linarith
    have hi : m <= 1 := by unfold m; linarith
    have mid := abs_le.mp close
    have pos := safe m m lo hi lo hi
      (by unfold m; rw [abs_le]; constructor <;> linarith)
      (by unfold m; rw [abs_le]; constructor <;> linarith)
    exact pos.ne' ((no_gain_iff hp hq lo hi lo hi).mpr rfl)
  intro apart u v a b c d l k
  apply gain_positive hp hq a b c d
  intro eq
  subst v
  rw [abs_le] at l k
  exact (not_le.mpr apart) (abs_le.mpr (by constructor <;> linarith))

theorem at_most_one {p : Real -> Real -> Real} (h : Assignment p)
    {x z : Real} (a : disk x z) : p x z <= 1 := by
  have b : disk (-x) (-z) := by simpa [disk] using a
  have mix := h.mix x z (-x) (-z) a b
  rw [add_neg_cancel,add_neg_cancel,zero_div,h.center] at mix
  linarith [h.nonneg _ _ b]

/-- An operational characterization using hypothetical binary experiments.
Information is counted by slot, never summed over correlated copies. -/
theorem information_iff (s : Finset I) (x z err : I -> Real) (e t : Nat) (d : Real)
    (physical : forall i, disk (x i) (z i)) (he : forall i, 0 <= err i)
    {prior : Real} (hp : 0 < prior) (hq : prior < 1) :
    quantum s x z err e t d <->
    (forall p q, Assignment p -> Assignment q ->
      d^2 <= (p 1 0 - q 1 0)^2 + (p 0 1 - q 0 1)^2 ->
      e + 2*t < (s.filter (fun i =>
        informative prior (p (x i) (z i)) (q (x i) (z i)) (err i))).card) := by
  unfold quantum
  refine forall_congr' (fun p => forall_congr' (fun q => ?_))
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro _
  rw [threshold _ _ _ _ _ _ he,not_le]
  have equal (i : I) := informative_iff (r := err i) hp hq
    (a.nonneg _ _ (physical i)) (at_most_one a (physical i))
    (b.nonneg _ _ (physical i)) (at_most_one b (physical i))
  simp only [separated,equal]

end Observer.Directional
