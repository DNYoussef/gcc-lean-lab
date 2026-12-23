import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- E8 joint spectral data as hypotheses, not a derivation of the root system. -/
noncomputable section
namespace E8Modes
set_option autoImplicit false

inductive Mode
  | oddLinear | oddRest | constant | traceFree | evenRest
deriving DecidableEq

open Mode

def c : Mode -> Real
  | oddLinear => 28
  | oddRest => -2
  | constant => 56
  | traceFree => 8
  | evenRest => -4

def o : Mode -> Real
  | oddLinear => 0
  | oddRest => 0
  | constant => 126
  | traceFree => -18
  | evenRest => 6

structure Filter where
  bias : Real
  contact : Real
  orth : Real
  mixed : Real
  twice : Real

def Filter.eval (p : Filter) (m : Mode) : Real :=
  p.bias + p.contact*c m + p.orth*o m + p.mixed*(c m*o m) + p.twice*(o m*o m)

def fit (f : Mode -> Real) : Filter :=
  let u := f oddLinear
  let v := f oddRest
  let w := f constant
  let s := f traceFree
  let t := f evenRest
  { bias := (u+14*v)/15
    contact := (u-v)/30
    orth := 37*u/2835 - 46*v/405 + w/15120 - 7*s/432 + 7*t/60
    mixed := u/11340 + 17*v/1620 + w/15120 - s/432 - t/120
    twice := -u/3780 - v/270 + w/30240 + s/864 + t/360 }

theorem interpolate (f : Mode -> Real) (m : Mode) : (fit f).eval m = f m := by
  cases m <;> simp only [fit, Filter.eval, c, o] <;> ring

def select (i m : Mode) : Real := if i = m then 1 else 0

/-- One affine dependence has nonzero weight on every joint mode. -/
theorem not_affine (i : Mode) (a b d : Real) :
    Not (forall m, a + b*c m + d*o m = select i m) := by
  intro h
  have z : -142*select i oddLinear - 518*select i oddRest +
      30*select i constant + 315*select i traceFree + 315*select i evenRest = 0 := by
    simp only [<- h, c, o]
    ring
  cases i <;> simp [select] at z

variable {V : Type} [AddCommGroup V] [Module Real V]

def Filter.run (p : Filter) (C O : Module.End Real V) (x : V) : V :=
  HSMul.hSMul p.bias x + HSMul.hSMul p.contact (C x) + HSMul.hSMul p.orth (O x) +
    HSMul.hSMul p.mixed (C (O x)) + HSMul.hSMul p.twice (O (O x))

/-- The same five coefficients isolate an entire component, regardless
    of its dimension. Only the displayed decomposition is assumed. -/
theorem project (C O : Module.End Real V) (x : Mode -> V)
    (hc : forall m, C (x m) = HSMul.hSMul (c m) (x m))
    (ho : forall m, O (x m) = HSMul.hSMul (o m) (x m)) (i : Mode) :
    (fit (select i)).run C O
      (x oddLinear + x oddRest + x constant + x traceFree + x evenRest) = x i := by
  let p := fit (select i)
  have step (m : Mode) : p.run C O (x m) = HSMul.hSMul (select i m) (x m) := by
    conv => rhs; rw [<- interpolate (select i) m]
    change p.run C O (x m) = HSMul.hSMul (p.eval m) (x m)
    simp only [Filter.run, Filter.eval, ho, hc, map_smul, add_smul, mul_smul]
    rw [smul_comm (o m) (c m)]
  have plus (y z : V) : p.run C O (y+z) = p.run C O y + p.run C O z := by
    simp only [Filter.run, map_add, smul_add]
    abel
  change p.run C O _ = _
  simp only [plus, step]
  cases i <;> simp [select]

def mix (t : Real) (m : Mode) := c m + t * o m

def Spaced (t g : Real) : Prop :=
  forall i j, Not (i = j) -> g <= |mix t i - mix t j|

/-- Fix the coefficient of C to one. Allowing subtraction improves the
    largest guaranteed absolute gap from four to six and a half. -/
theorem signed_best :
    And (Spaced (-3/4) (13/2))
      (forall t g : Real, -1 <= t -> t <= 1 -> Spaced t g ->
        And (g <= 13/2) (g = 13/2 -> t = -3/4)) := by
  constructor
  . intro i j h
    cases i <;> cases j <;> first | exact (h rfl).elim | norm_num [mix, c, o]
  . intro t g lo hi h
    have a := h oddLinear traceFree (by decide)
    have b := h oddRest evenRest (by decide)
    simp only [mix, c, o, le_abs] at a b
    rcases a with a | a <;> rcases b with b | b <;>
      constructor <;> first | linarith | intro e; linarith

theorem positive_best :
    And (Spaced 1 4)
      (forall t g : Real, 0 <= t -> t <= 1 -> Spaced t g ->
        And (g <= 4) (g = 4 -> t = 1)) := by
  constructor
  . intro i j h
    cases i <;> cases j <;> first | exact (h rfl).elim | norm_num [mix, c, o]
  . intro t g lo hi h
    have a := h oddRest evenRest (by decide)
    simp only [mix, c, o, le_abs] at a
    rcases a with a | a <;> constructor <;> first | linarith | intro e; linarith

/-- A nearest-level observation within a strict half-gap identifies
    the original mode, with no distributional assumption on noise. -/
theorem no_confusion {t g y : Real} {i j : Mode} (h : Spaced t g)
    (a : |mix t i - y| < g/2) (b : |mix t j - y| < g/2) : i = j := by
  by_contra ne
  have d := h i j ne
  rw [le_abs] at d
  rw [abs_lt] at a b
  rcases d with d | d <;> linarith

theorem endpoint_tie :
    And (|mix (-3/4) oddLinear - 99/4| = 13/4)
        (|mix (-3/4) traceFree - 99/4| = 13/4) := by
  norm_num [mix, c, o]

def Exceptional (t : Real) : Prop :=
  Or (t = -2/9) (Or (t = -10/9) (Or (t = 16/3)
  (Or (t = -29/63) (Or (t = 5/9) (Or (t = 1/3)
  (Or (t = -1/3) (Or (t = -1/2) (t = 1/2))))))))

theorem ambiguity (t : Real) :
    Iff (Not (Function.Injective (mix t))) (Exceptional t) := by
  constructor
  . intro h
    by_contra hn
    apply h
    intro i j e
    unfold Exceptional at hn
    simp only [not_or] at hn
    cases i <;> cases j <;> first | rfl | (exfalso; norm_num [mix, c, o] at e <;> grind)
  . intro h inj
    have s (i j : Mode) (n : Not (i = j)) (e : mix t i = mix t j) : False :=
      n (inj e)
    rcases h with h | h | h | h | h | h | h | h | h <;> subst t
    . exact s oddLinear constant (by decide) (by norm_num [mix,c,o])
    . exact s oddLinear traceFree (by decide) (by norm_num [mix,c,o])
    . exact s oddLinear evenRest (by decide) (by norm_num [mix,c,o])
    . exact s oddRest constant (by decide) (by norm_num [mix,c,o])
    . exact s oddRest traceFree (by decide) (by norm_num [mix,c,o])
    . exact s oddRest evenRest (by decide) (by norm_num [mix,c,o])
    . exact s constant traceFree (by decide) (by norm_num [mix,c,o])
    . exact s constant evenRest (by decide) (by norm_num [mix,c,o])
    . exact s traceFree evenRest (by decide) (by norm_num [mix,c,o])

end E8Modes
#print axioms E8Modes.interpolate
#print axioms E8Modes.not_affine
#print axioms E8Modes.project
#print axioms E8Modes.signed_best
#print axioms E8Modes.positive_best
#print axioms E8Modes.no_confusion
#print axioms E8Modes.endpoint_tie
#print axioms E8Modes.ambiguity
