import Mathlib.Tactic.DeriveFintype
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Instantaneous squared coherence for four oscillators, zero intrinsic
frequencies in a rotating frame, equal coupling K on each cycle edge.
No assumption that the order parameter is nonzero after a pulse. -/
noncomputable section
open Real
namespace Discovery.Ring

def vel (K a b d : ℝ) : ℝ := K * (sin (b-a) + sin (d-a))
def X (a b c d : ℝ) : ℝ := cos a + cos b + cos c + cos d
def Y (a b c d : ℝ) : ℝ := sin a + sin b + sin c + sin d
def Q (a b c d : ℝ) : ℝ := (X a b c d ^ 2 + Y a b c d ^ 2) / 16

def dX (K a b c d : ℝ) : ℝ :=
  -sin a * vel K a b d + -sin b * vel K b c a +
    -sin c * vel K c d b + -sin d * vel K d a c
def dY (K a b c d : ℝ) : ℝ :=
  cos a * vel K a b d + cos b * vel K b c a +
    cos c * vel K c d b + cos d * vel K d a c

def slope (K a b c d : ℝ) : ℝ :=
  (X a b c d * dX K a b c d + Y a b c d * dY K a b c d) / 8

/-- Pointwise equations of motion suffice. No integration or uniqueness
hypothesis is used to compute the derivative. -/
structure FlowAt (K : ℝ) (a b c d : ℝ → ℝ) (s : ℝ) : Prop where
  A : HasDerivAt a (vel K (a s) (b s) (d s)) s
  B : HasDerivAt b (vel K (b s) (c s) (a s)) s
  C : HasDerivAt c (vel K (c s) (d s) (b s)) s
  D : HasDerivAt d (vel K (d s) (a s) (c s)) s

theorem slope_eq {K s : ℝ} {a b c d : ℝ → ℝ} (f : FlowAt K a b c d s) :
    HasDerivAt (fun t => Q (a t) (b t) (c t) (d t))
      (slope K (a s) (b s) (c s) (d s)) s := by
  have dx : HasDerivAt (fun t => X (a t) (b t) (c t) (d t))
      (dX K (a s) (b s) (c s) (d s)) s :=
    ((f.A.cos.add f.B.cos).add f.C.cos).add f.D.cos
  have dy : HasDerivAt (fun t => Y (a t) (b t) (c t) (d t))
      (dY K (a s) (b s) (c s) (d s)) s :=
    ((f.A.sin.add f.B.sin).add f.C.sin).add f.D.sin
  unfold Q slope
  convert (((dx.pow 2).add (dy.pow 2)).div_const 16) using 1
  ring

/-- Advance only the first site through any angle u in the alternating state. -/
theorem one_B (K u : ℝ) :
    slope K u π 0 π = K * sin u ^ 2 / 2 := by
  simp only [slope,X,Y,dX,dY,vel,sin_sub,sin_pi,cos_pi,sin_zero,cos_zero]
  ring

/-- The adjacent-pairs state's one-site response is half the alternating one. -/
theorem one_C (K u : ℝ) :
    slope K u 0 π π = K * sin u ^ 2 / 4 := by
  simp only [slope,X,Y,dX,dY,vel,sin_sub,sin_pi,cos_pi,sin_zero,cos_zero]
  ring

inductive State | A | B | C
  deriving DecidableEq, Fintype
open State

/-- Two allowed pulse positions. False advances sites 1,2 and true advances
sites 2,3. Both use an angle of π/2 and a fresh copy of the original state. -/
def readout (K : ℝ) : State → Bool → ℝ
  | A, false => slope K (π/2) (π/2+π/2) π (π+π/2)
  | A, true  => slope K 0 (π/2+π/2) (π+π/2) (π+π/2)
  | B, false => slope K (π/2) (π+π/2) 0 π
  | B, true  => slope K 0 (π+π/2) (π/2) π
  | C, false => slope K (π/2) (π/2) π π
  | C, true  => slope K 0 (π/2) (π+π/2) π

def code (K : ℝ) : State → Bool → ℝ
  | A, _     => K/2
  | B, _     => 0
  | C, false => K
  | C, true  => 0

theorem readout_eq (K : ℝ) (a : State) (w : Bool) : readout K a w = code K a w := by
  cases a <;> cases w <;>
    simp only [readout,code,slope,X,Y,dX,dY,vel,sin_sub,sin_add,cos_add,
      sin_pi,cos_pi,sin_zero,cos_zero,sin_pi_div_two,cos_pi_div_two] <;> ring
end Discovery.Ring
