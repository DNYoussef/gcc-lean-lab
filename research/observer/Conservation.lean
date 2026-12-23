import Gravity
import Mathlib.LinearAlgebra.Pi
/-!
The conservation step of Jacobson (gr-qc/9504004), after the null
contractions have been supplied. Differential identities are hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace Observer.Gravity

abbrev Evaluations (P : Type) := P -> Real -> Real -> Real -> Real -> Real
def field {P : Type} (R : P -> SymForm) : Evaluations P := fun p => (R p).q
def scale {P : Type} (f : P -> Real) : Evaluations P :=
  fun p t x y z => f p * metric t x y z
def halfTrace {P : Type} (R : P -> SymForm) : P -> Real :=
  fun p => ((R p).tt - (R p).xx - (R p).yy - (R p).zz) / 2

/-- Conservation and the contracted Bianchi identity reduce the free
pointwise metric coefficient to one global constant after trace reversal.
This is an abstract linear model, with no construction of spacetime. -/
theorem conserved_equation {P W : Type} [AddCommGroup W] [Module Real W]
    (R T : P -> SymForm) (k : Real)
    (div : LinearMap (RingHom.id Real) (Evaluations P) W) (grad : LinearMap (RingHom.id Real) (P -> Real) W)
    (compat : forall f, div (scale f) = grad f)
    (connected : forall f, grad f = 0 -> Exists fun c : Real => forall p, f p = c)
    (bianchi : div (field R) = grad (halfTrace R))
    (conserved : div (field T) = 0)
    (h : forall p, nine (fun t x y z => (R p).q t x y z = k * (T p).q t x y z)) :
    Exists fun L : Real => forall p t x y z,
      (R p).q t x y z - halfTrace R p * metric t x y z + L * metric t x y z =
        k * (T p).q t x y z := by
  have point := fun p => (criterion (R p) (T p) k).mp (h p)
  let f := fun p => Classical.choose (point p)
  have hf := fun p => Classical.choose_spec (point p)
  have eq : field R - HSMul.hSMul k (field T) = scale f := by
    funext p t x y z
    exact hf p t x y z
  have same := congrArg div eq
  rw [map_sub, map_smul, conserved, smul_zero, sub_zero, bianchi, compat] at same
  have zero : grad (f - halfTrace R) = 0 := by rw [map_sub, same, sub_self]
  cases connected _ zero
  rename_i c hc
  refine Exists.intro (-c) ?_
  intro p t x y z
  have val : f p - halfTrace R p = c := hc p
  have e : (R p).q t x y z - k * (T p).q t x y z = f p * metric t x y z := hf p t x y z
  linarith only [e, congrArg (fun a => a * metric t x y z) val]

end Observer.Gravity
#print axioms Observer.Gravity.conserved_equation
