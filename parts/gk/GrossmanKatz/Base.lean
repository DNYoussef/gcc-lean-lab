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
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace GK

abbrev Scale (A : Type*) := ℝ ≃ A
abbrev Pos := {x : ℝ // 0 < x}
def classical : Scale ℝ := Equiv.refl ℝ

def geometric : Scale Pos where
  toFun x := ⟨Real.exp x, Real.exp_pos x⟩
  invFun y := Real.log y.val
  left_inv := Real.log_exp
  right_inv y := Subtype.ext (Real.exp_log y.property)

@[simp] theorem classical_apply (t : ℝ) : classical t = t := rfl
@[simp] theorem classical_symm (t : ℝ) : classical.symm t = t := rfl
@[simp] theorem geometric_apply (t : ℝ) : (geometric t).val = Real.exp t := rfl
@[simp] theorem geometric_symm (x : Pos) : geometric.symm x = Real.log x.val := rfl

variable {A B C : Type*}

def add (α : Scale A) (x y : A) := α (α.symm x + α.symm y)
def sub (α : Scale A) (x y : A) := α (α.symm x - α.symm y)
def mul (α : Scale A) (x y : A) := α (α.symm x * α.symm y)
def div (α : Scale A) (x y : A) := α (α.symm x / α.symm y)
def lt (α : Scale A) (x y : A) := α.symm x < α.symm y
def convert (α : Scale A) (β : Scale B) (x : A) := β (α.symm x)

def coord (α : Scale A) (β : Scale B) (f : A → B) (t : ℝ) : ℝ := β.symm (f (α t))
def lift (α : Scale A) (β : Scale B) (g : ℝ → ℝ) (x : A) : B := β (g (α.symm x))

@[simp] theorem coord_lift (α : Scale A) (β : Scale B) (g : ℝ → ℝ) :
    coord α β (lift α β g) = g := by funext t; simp [coord, lift]
@[simp] theorem lift_coord (α : Scale A) (β : Scale B) (f : A → B) :
    lift α β (coord α β f) = f := by funext x; simp [coord, lift]
@[simp] theorem coord_symm (α : Scale A) (β : Scale B) (f : A → B) (x : A) :
    coord α β f (α.symm x) = β.symm (f x) := by simp [coord]

def gradient (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : B :=
  β ((β.symm (f b) - β.symm (f a)) / (α.symm b - α.symm a))

/-- Evidence that a derivative exists with the specified value. -/
def HasD (α : Scale A) (β : Scale B) (f : A → B) (d : B) (a : A) : Prop :=
  HasDerivAt (coord α β f) (β.symm d) (α.symm a)

def D (α : Scale A) (β : Scale B) (f : A → B) (a : A) : B :=
  β (deriv (coord α β f) (α.symm a))

def integral (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : B :=
  β (∫ t in α.symm a..α.symm b, coord α β f t)

def average (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : B :=
  β ((∫ t in α.symm a..α.symm b, coord α β f t) / (α.symm b - α.symm a))

def uniform (α : Scale A) (β : Scale B) (m c : ℝ) : A → B :=
  lift α β (fun t => m * t + c)

/-- A positive continuous density in real coordinates. -/
structure Weight where
  w : ℝ → ℝ
  cont : Continuous w
  pos : ∀ t, 0 < w t

instance : CoeFun Weight (fun _ => ℝ → ℝ) := ⟨Weight.w⟩

def Weight.unit : Weight := ⟨fun _ => 1, continuous_const, fun _ => one_pos⟩

def Weight.mass (u : Weight) (a b : ℝ) : ℝ := ∫ t in a..b, u t
def Weight.integral (u : Weight) (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, u t * f t
def Weight.average (u : Weight) (f : ℝ → ℝ) (a b : ℝ) : ℝ := u.integral f a b / u.mass a b

end GK
