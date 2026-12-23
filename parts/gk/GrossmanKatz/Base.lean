import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # Real coordinates for generated arithmetics

A generator is a bijection from the reals to its own realm. Taking the realm
as a type avoids applying an inverse to a number outside its domain.
All limits, continuity and order refer to real coordinates unless specified.

## What this file supplies

This file gives the definitions and simplification lemmas for real coordinates.
A `Scale A` is a bijection `alpha : R <-> A` between the real
numbers and a type `A` (the "realm" of the generated arithmetic). To do arithmetic or calculus
on `A` we decode a point to its real coordinate with `alpha.symm`, do the ordinary real
operation, and encode the answer back with `alpha`. So `add alpha x y` is `alpha (alpha.symm x +
alpha.symm y)`, and likewise for `sub`, `mul` and `div`. The relation `lt` compares
the decoded real coordinates and returns a proposition.

For a function `f : A -> B` between two realms, `coord alpha beta f` is the real function
`t |-> beta.symm (f (alpha t))`: read the input through `alpha`, the output through `beta`. The
generated derivative `D`, gradient, integral and average encode with `beta` the corresponding
ordinary real values computed in coordinates. `HasD` asserts that the coordinate function
has a derivative equal to the decoded proposed value. `coord_lift` and `lift_coord` say that
`coord` and `lift` are inverse to each other.

Total conventions. Division by zero and the real derivative at a point of
nondifferentiability both give zero. Thus `gradient` at equal endpoints and `D` where
no derivative exists give `beta 0`. The generated integral and average also give `beta 0`
if the coordinate function fails to be interval integrable between the decoded endpoints.
Use `HasD` when existence matters.

## How the route compares with the literature

The definitions are the conjugation recipe of the general calculus: the authors' web site records
that Sect. 6.8 (pp. 44-45) of [GrossmanKatz1972] describes the general calculus of two generators
as the classical calculus of `beta^-1 f alpha`, mapped back. Here `coord` forms the real
function. The generated operations then encode their results. We used the authors' account
of Section 6.8 and the 1973 review quoted there. We did not consult the book directly.
Encoding the operations by `Equiv` rather than by partial inverses is a choice of this library:
a realm that is a type makes `alpha.symm` total.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972 (original publication year), isbn:0912938013 (the authors' web site was
  read; the book was not opened for this file).
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace GK

/-- A generator: a bijection between the real numbers and a realm `A`. `alpha t` is the point of
`A` with coordinate `t`, and `alpha.symm x` is the coordinate of `x`. -/
abbrev Scale (A : Type*) := ℝ ≃ A
/-- The positive real numbers as a type, the realm of the geometric arithmetic. -/
abbrev Pos := {x : ℝ // 0 < x}
/-- The identity generator: the ordinary real arithmetic and calculus. -/
def classical : Scale ℝ := Equiv.refl ℝ

/-- The exponential generator, a bijection from the reals onto the positive reals. It makes
addition the ordinary product and gives the geometric (multiplicative) calculus. -/
def geometric : Scale Pos where
  toFun x := ⟨Real.exp x, Real.exp_pos x⟩
  invFun y := Real.log y.val
  -- log undoes exp on the reals
  left_inv := Real.log_exp
  -- exp undoes log on positive reals (`Real.exp_log` needs positivity)
  right_inv y := Subtype.ext (Real.exp_log y.property)

/-- Under the identity generator a number is its own coordinate. -/
@[simp] theorem classical_apply (t : ℝ) : classical t = t := rfl
/-- Decoding under the identity generator changes nothing. -/
@[simp] theorem classical_symm (t : ℝ) : classical.symm t = t := rfl
/-- The geometric generator sends the coordinate `t` to the positive number `exp t`. -/
@[simp] theorem geometric_apply (t : ℝ) : (geometric t).val = Real.exp t := rfl
/-- Decoding under the geometric generator is the natural logarithm. -/
@[simp] theorem geometric_symm (x : Pos) : geometric.symm x = Real.log x.val := rfl

-- From here on A, B, C are realms (arbitrary types), each carrying its own generator.
variable {A B C : Type*}

/-- Generated addition: decode both points, add the real coordinates, encode. -/
def add (α : Scale A) (x y : A) := α (α.symm x + α.symm y)
/-- Generated subtraction, by the same decode-operate-encode recipe. -/
def sub (α : Scale A) (x y : A) := α (α.symm x - α.symm y)
/-- Generated multiplication, by the same decode-operate-encode recipe. -/
def mul (α : Scale A) (x y : A) := α (α.symm x * α.symm y)
/-- Generated division (total: dividing by the zero coordinate gives coordinate 0). -/
def div (α : Scale A) (x y : A) := α (α.symm x / α.symm y)
/-- Generated order: `x < y` exactly when the coordinate of `x` is below that of `y`. -/
def lt (α : Scale A) (x y : A) := α.symm x < α.symm y
/-- Convert a point of one realm to the point of another realm with the same coordinate. -/
def convert (α : Scale A) (β : Scale B) (x : A) := β (α.symm x)

/-- The real coordinate function of f is `t |-> beta.symm (f (alpha t))`.
A generated limit uses the decoded target. The generated derivative and integral encode
the real results with beta. -/
def coord (α : Scale A) (β : Scale B) (f : A → B) (t : ℝ) : ℝ := β.symm (f (α t))
/-- Inverse recipe to `coord`: turn a real function `g` into a function from `A` to `B` by
decoding the input, applying `g`, and encoding the output. -/
def lift (α : Scale A) (β : Scale B) (g : ℝ → ℝ) (x : A) : B := β (g (α.symm x))

/-- Reading the coordinates of a lifted real function returns that function. -/
@[simp] theorem coord_lift (α : Scale A) (β : Scale B) (g : ℝ → ℝ) :
    coord α β (lift α β g) = g := by funext t; simp [coord, lift]
/-- Lifting the coordinate function of `f` returns `f`; so `coord` loses no information. -/
@[simp] theorem lift_coord (α : Scale A) (β : Scale B) (f : A → B) :
    lift α β (coord α β f) = f := by funext x; simp [coord, lift]
/-- At a point with coordinate `alpha.symm x`, the coordinate function takes the coordinate of
`f x`. -/
@[simp] theorem coord_symm (α : Scale A) (β : Scale B) (f : A → B) (x : A) :
    coord α β f (α.symm x) = β.symm (f x) := by simp [coord]

/-- The generated difference quotient of `f` between `a` and `b`: the real slope of the
coordinate function, encoded in `B`. At equal endpoints it is `beta 0` (division by zero). -/
def gradient (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : B :=
  β ((β.symm (f b) - β.symm (f a)) / (α.symm b - α.symm a))

/-- Evidence that a derivative exists with the specified value `d` at `a`: the coordinate
function has real derivative `beta.symm d` at the coordinate `alpha.symm a`. -/
def HasD (α : Scale A) (β : Scale B) (f : A → B) (d : B) (a : A) : Prop :=
  HasDerivAt (coord α β f) (β.symm d) (α.symm a)

/-- The generated derivative at `a`: the real `deriv` of the coordinate function, encoded in `B`.
It is `beta 0` where the coordinate function is not differentiable, so it certifies nothing
by itself; use `HasD`. -/
def D (α : Scale A) (β : Scale B) (f : A → B) (a : A) : B :=
  β (deriv (coord α β f) (α.symm a))

/-- The generated integral from `a` to `b`: the real interval integral of the coordinate
function between the coordinates of `a` and `b`, encoded in `B`. -/
def integral (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : B :=
  β (∫ t in α.symm a..α.symm b, coord α β f t)

/-- The generated average on `[a, b]`: the real mean value of the coordinate function (integral
divided by the coordinate length), encoded in `B`. At `a = b` it is `beta 0`. -/
def average (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : B :=
  β ((∫ t in α.symm a..α.symm b, coord α β f t) / (α.symm b - α.symm a))

/-- The uniform functions: those whose coordinate function is affine, `t |-> m * t + c`. -/
def uniform (α : Scale A) (β : Scale B) (m c : ℝ) : A → B :=
  lift α β (fun t => m * t + c)

/-- A positive continuous density `w` in real coordinates, used to weight averages. The
fields record that it is continuous, hence integrable between finite real endpoints, and positive. -/
structure Weight where
  w : ℝ → ℝ
  cont : Continuous w
  pos : ∀ t, 0 < w t

-- Let a weight be applied like the function it carries.
instance : CoeFun Weight (fun _ => ℝ → ℝ) := ⟨Weight.w⟩

/-- The constant weight 1. -/
def Weight.unit : Weight := ⟨fun _ => 1, continuous_const, fun _ => one_pos⟩

/-- The oriented integral of u from a to b. For a <= b this is the weight of [a,b]. -/
def Weight.mass (u : Weight) (a b : ℝ) : ℝ := ∫ t in a..b, u t
/-- The weighted integral of `f`: the integral of `u * f`. -/
def Weight.integral (u : Weight) (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, u t * f t
/-- The weighted average of `f`: weighted integral divided by mass. -/
def Weight.average (u : Weight) (f : ℝ → ℝ) (a b : ℝ) : ℝ := u.integral f a b / u.mass a b

end GK
