import Anchor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases

/-! Shrinking samples motivate the model. The input is the existence of
rate sequences. By `rate_iff` this is equivalent to equality of the
specified contractions.
Curvature focusing, heat flux and conservation are physical hypotheses.
A symmetric tensor here is pointwise data, not a metric construction. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Gravity
open Filter

/-- On a single ray, the two rates converge to the indicated contractions.
The residual tends to zero, with a common calibration k. -/
def balance (R T : SymForm) (k t x y z : Real) : Prop :=
  Exists fun areaRate : Nat -> Real => Exists fun fluxRate : Nat -> Real =>
    Tendsto areaRate atTop (nhds (R.q t x y z)) /\
    Tendsto fluxRate atTop (nhds (T.q t x y z)) /\
    Tendsto (fun n => areaRate n - k*fluxRate n) atTop (nhds 0)

theorem rate_iff (R T : SymForm) (k t x y z : Real) :
    balance R T k t x y z <-> R.q t x y z = k*T.q t x y z := by
  constructor
  . intro h
    apply Exists.elim h
    intro a ha
    apply Exists.elim ha
    intro f hf
    exact sub_eq_zero.mp (tendsto_nhds_unique (hf.1.sub (hf.2.1.const_mul k)) hf.2.2)
  intro eq
  refine Exists.intro (fun _ => R.q t x y z) (Exists.intro (fun _ => T.q t x y z)
    (And.intro tendsto_const_nhds (And.intro tendsto_const_nhds ?_)))
  simp only [eq,sub_self]
  exact tendsto_const_nhds

theorem from_rates {P W : Type} [AddCommGroup W] [Module Real W]
    (R T : P -> SymForm) (k : Real)
    (div : LinearMap (RingHom.id Real) (Evaluations P) W)
    (grad : LinearMap (RingHom.id Real) (P -> Real) W)
    (compat : forall f, div (scale f) = grad f)
    (connected : forall f, grad f = 0 -> Exists fun c : Real => forall p, f p = c)
    (bianchi : div (field R) = grad (halfTrace R))
    (conserved : div (field T) = 0)
    (h : forall p, nine (balance (R p) (T p) k)) :
    Exists fun L => Solves R T k L := by
  apply conserved_equation R T k div grad compat connected bianchi conserved
  intro p
  simpa only [nine,rate_iff] using h p

/-- A clock reading fixes the remaining metric multiple. -/
theorem nine_and_clock (R S : SymForm)
    (h : nine (fun t x y z => R.q t x y z = S.q t x y z))
    (clock : R.q 1 0 0 0 = S.q 1 0 0 0) :
    forall t x y z, R.q t x y z = S.q t x y z := by
  have eq := (criterion R S 1).mp (by simpa only [one_mul] using h)
  apply Exists.elim eq
  intro c hc
  have zero := hc 1 0 0 0
  norm_num [clock,metric] at zero
  intro t x y z
  have cz : c = 0 := by linarith
  simpa [cz,sub_eq_zero] using hc t x y z

private def tensor (v : Fin 10 -> Real) :=
  SymForm.mk (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)

private def samples {n : Nat} (t x y z : Fin n -> Real) :
    LinearMap (RingHom.id Real) (Fin 10 -> Real) (Option (Fin n) -> Real) where
  toFun v := fun i => i.elim (v 0) (fun j => (tensor v).q (t j) (x j) (y j) (z j))
  map_add' a b := by
    funext i
    cases i <;> simp [tensor,SymForm.q]
    ring
  map_smul' r a := by
    funext i
    cases i <;> simp [tensor,SymForm.q]
    ring

set_option maxHeartbeats 1200000 in
private theorem faithful {a b : Fin 10 -> Real}
    (h : forall t x y z, (tensor a).q t x y z = (tensor b).q t x y z) : a = b := by
  have t := h 1 0 0 0
  have x := h 0 1 0 0
  have y := h 0 0 1 0
  have z := h 0 0 0 1
  have tx := h 1 1 0 0
  have ty := h 1 0 1 0
  have tz := h 1 0 0 1
  have xy := h 0 1 1 0
  have xz := h 0 1 0 1
  have yz := h 0 0 1 1
  norm_num [tensor,SymForm.q] at t x y z tx ty tz xy xz yz
  funext i
  fin_cases i <;> linarith!

/-- No list of fewer than nine extra scalar contractions, even arbitrary
ones, can identify an unrestricted symmetric form with a clock supplied. -/
theorem minimum_with_clock {n : Nat} (t x y z : Fin n -> Real)
    (identifies : forall R S : SymForm, R.q 1 0 0 0 = S.q 1 0 0 0 ->
      (forall i, R.q (t i) (x i) (y i) (z i) = S.q (t i) (x i) (y i) (z i)) ->
      forall a b c d, R.q a b c d = S.q a b c d) :
    9 <= n := by
  have inj : Function.Injective (samples t x y z) := by
    intro a b eq
    apply faithful
    apply identifies
    . have k : a 0 = b 0 := congrFun eq none
      norm_num [tensor,SymForm.q,k]
    intro i
    exact congrFun eq (some i)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_option,
    Fintype.card_fin] at dim
  omega

end Observer.Gravity
