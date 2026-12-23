import Discovery.Additive
import Records

/-! Calibrated readings in a common protocol. Different slots may test different
directions. Fixed source events and a common availability mask are assumed.
Only the record locations transform here, not the values of coordinate times. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Arrivals
open Finset Observer.Records
variable {I : Type} [DecidableEq I]

def separated (s : Finset I) (x z err : I -> Real) : Finset I :=
  s.filter (fun i => 2 * err i < abs (x i - z i))

def fits (s erased bad : Finset I) (x y err : I -> Real) : Prop :=
  forall i, Membership.mem s i -> Not (Membership.mem erased i) ->
    Not (Membership.mem bad i) -> abs (y i - x i) <= err i

def ambiguous (s : Finset I) (x z err : I -> Real) (e t : Nat) : Prop :=
  exists E B C : Finset I, E.card <= e /\ B.card <= t /\ C.card <= t /\
    exists y : I -> Real, fits s E B x y err /\ fits s E C z y err

/-- Overlapping closed error bars include the equality case. -/
theorem threshold (s : Finset I) (x z err : I -> Real) (e t : Nat)
    (h : forall i, 0 <= err i) :
    ambiguous s x z err e t <-> (separated s x z err).card <= e + 2*t := by
  exact Discovery.Additive.threshold s x z err e t h

/-- Every choice of k slots must contain a disagreement for this pair.
Under bounded error the disagreement must have disjoint closed error bars. -/
theorem enough (s : Finset I) (x z err : I -> Real) (e t k : Nat)
    (h : forall i, 0 <= err i)
    (few : (s.filter (fun i => abs (x i - z i) <= 2 * err i)).card < k)
    (many : k + e + 2*t <= s.card) : Not (ambiguous s x z err e t) := by
  rw [threshold s x z err e t h]
  have sum := card_filter_add_card_filter_not (s := s)
    (fun i => 2 * err i < abs (x i - z i))
  simp only [not_lt] at sum
  unfold separated
  omega

/-- Static planar example. In the common chart the squared transit times
differ only by a cross term. For distinct coefficients the only blind
directions are the axes. No positivity outside the given probes is inferred. -/
theorem axes (s : Finset I) (u v x z : I -> Real) (a b : Real) (diff : a = b -> False)
    (hx : forall i, x i ^ 2 = u i ^ 2 + v i ^ 2 + a * (u i * v i))
    (hz : forall i, z i ^ 2 = u i ^ 2 + v i ^ 2 + b * (u i * v i))
    (pos : forall i, 0 <= x i /\ 0 <= z i) (e t : Nat) :
    ambiguous s x z (fun _ => 0) e t <->
      (s.filter (fun i => Not (u i * v i = 0))).card <= e + 2*t := by
  rw [threshold s x z _ e t (fun _ => le_rfl)]
  have eq : separated s x z (fun _ => 0) = s.filter (fun i => Not (u i * v i = 0)) := by
    ext i
    simp only [separated, mem_filter, mul_zero, abs_pos, sub_ne_zero]
    apply and_congr_right
    intro _
    have h := pos i
    constructor
    . intro ne zero
      apply ne
      have sq : x i ^ 2 = z i ^ 2 := by rw [hx, hz, zero, mul_zero, mul_zero]
      nlinarith [h.1,h.2]
    . intro ne same
      have prod : (a - b) * (u i * v i) = 0 := by
        rw [sub_mul]
        linarith [hx i, hz i, congrArg (fun r : Real => r ^ 2) same]
      exact diff (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right ne))
  rw [eq]

variable [Fintype I] {V : Type} [NormedAddCommGroup V] [InnerProductSpace Real V]

theorem survives (src : I -> Prod Real V) {p q : Prod Real V}
    (later : Observer.Frames.reaches p q) (x z err : I -> Real) (e t : Nat)
    (h : forall i, 0 <= err i) :
    Not (ambiguous (available src p) x z err e t) ->
    Not (ambiguous (available src q) x z err e t) := by
  rw [threshold _ _ _ _ _ _ h, threshold _ _ _ _ _ _ h]
  classical
  intro known lost
  apply known
  refine le_trans (card_le_card ?_) lost
  intro i hi
  have hs := (mem_filter.mp hi).1
  have gap := (mem_filter.mp hi).2
  exact mem_filter.mpr (And.intro (mem_filter.mpr
    (And.intro (mem_univ i) (causal_trans (mem_filter.mp hs).2 later))) gap)

end Observer.Arrivals
#print axioms Observer.Arrivals.threshold
#print axioms Observer.Arrivals.enough
#print axioms Observer.Arrivals.axes
#print axioms Observer.Arrivals.survives
