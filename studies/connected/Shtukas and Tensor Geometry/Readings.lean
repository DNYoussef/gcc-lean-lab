import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/- Finite statistics on a nonempty uniform source. No arithmetic geometry imports. -/
namespace Reading
open Finset
open scoped Classical
noncomputable section

variable {X A : Type} [Fintype X]

def fiber (f : X -> A) (x : X) : Finset X := univ.filter fun y => f x = f y

def surprise (f : X -> A) (x : X) : Real :=
  Real.log ((Fintype.card X : Real) / (fiber f x).card)

def avg (h : X -> Real) : Real := (univ.sum h) / (Fintype.card X : Real)

def H (f : X -> A) : Real := avg (surprise f)

def variance (f : X -> A) : Real := avg fun x => (surprise f x - H f)^2

def copies (f : X -> A) (n : Nat) : (Fin n -> X) -> (Fin n -> A) :=
  fun w i => f (w i)

def paired {B : Type} (f : X -> A) (g : X -> B) : X -> Prod A B :=
  fun x => (f x, g x)

end
end Reading
