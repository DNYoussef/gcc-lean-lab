import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single explicit midpoint step on the positive branch of a decreasing arc. -/
namespace Connections.DecreasingArc
noncomputable section
variable {a b k y x lo hi : Real}

def z (k a y x : Real) := y^2 - k * (x^2 - a^2)
def height (k a y x : Real) := Real.sqrt (z k a y x)
def rate (k x v : Real) := (-k*x/v) * (2*v)
def mid (k a b y : Real) := y^2 + (b-a) * rate k a y / 2
def finish (k a b y : Real) :=
  y^2 + (b-a) * rate k (a+(b-a)/2) (Real.sqrt (mid k a b y))

private lemma square (p : 0 <= x) (q : x <= y) : x^2 <= y^2 := by
  simpa only [sq] using mul_self_le_mul_self p q

theorem bounds (hl : 0 < lo) (hh : 0 < hi) (v : Real)
    (l : lo^2 <= v) (u : v <= hi^2) :
    lo <= Real.sqrt v /\ Real.sqrt v <= hi := by
  constructor
  next => exact (Real.sqrt_sq hl.le).symm.le.trans (Real.sqrt_le_sqrt l)
  next => exact (Real.sqrt_le_sqrt u).trans (Real.sqrt_sq hh.le).le

/-- A positive lower bound at the end protects the decreasing arc. -/
theorem path (ha : 0 <= a) (hk : 0 <= k) (hy : 0 < y)
    (hl : 0 < lo) (top : y <= hi) (bot : lo^2 <= z k a y b)
    (ax : a <= x) (xb : x <= b) :
    (lo <= height k a y x /\ height k a y x <= hi) /\
    HasDerivAt (height k a y) (-k*x/height k a y x) x := by
  have lx := square (ha.trans ax) xb
  have ux := square ha ax
  have l : lo^2 <= z k a y x :=
    bot.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub lx le_rfl) hk))
  have u : z k a y x <= hi^2 :=
    (sub_le_self _ (mul_nonneg hk (sub_nonneg.mpr ux))).trans (square hy.le top)
  refine And.intro (bounds hl (hy.trans_le top) _ l u) ?_
  have d : HasDerivAt (z k a y) (k * (2*x) * (-1)) x := by
    unfold z
    convert (hasDerivAt_const x (y^2)).sub
      (((hasDerivAt_pow 2 x).sub_const (a^2)).const_mul k) using 1
    norm_num
  unfold height
  convert d.sqrt (lt_of_lt_of_le (pow_pos hl 2) l).ne' using 1
  ring

/-- The predictor lies between the terminal and initial squares. The
    actual second slope decodes that predictor before dividing by it. -/
theorem step (ha : 0 <= a) (ab : a < b) (hk : 0 <= k) (hy : 0 < y)
    (hl : 0 < lo) (top : y <= hi) (bot : lo^2 <= z k a y b) :
    height k a y a = y /\
    (lo <= Real.sqrt (mid k a b y) /\ Real.sqrt (mid k a b y) <= hi) /\
    finish k a b y = z k a y b /\ Real.sqrt (finish k a b y) = height k a y b := by
  have r : rate k a y = -2*k*a := by unfold rate; field_simp
  have m : mid k a b y = y^2 - k*a*(b-a) := by unfold mid; rw [r]; ring
  have l : lo^2 <= mid k a b y := by
    apply bot.trans
    rw [m]
    unfold z
    have hb := ha.trans ab.le
    nlinarith only [mul_nonneg (mul_nonneg hk hb) (sub_nonneg.mpr ab.le)]
  have u : mid k a b y <= hi^2 := by
    rw [m]
    exact (sub_le_self _ (by have := sub_pos.mpr ab; positivity)).trans
      (square hy.le top)
  have valid := bounds hl (hy.trans_le top) _ l u
  have nz := (hl.trans_le valid.1).ne'
  have last : finish k a b y = z k a y b := by
    unfold finish rate z
    field_simp
    ring
  exact And.intro (by simp [height,z,Real.sqrt_sq hy.le])
    (And.intro valid (And.intro last (by rw [last]; rfl)))

/-- The predictor square and final square are exact decimal rationals. -/
theorem exampleSquares :
    mid 0.15 0.20 0.56 2.70 = 7.2792 /\ finish 0.15 0.20 0.56 2.70 = 7.24896 := by
  have e := step (a := 0.20) (b := 0.56) (k := 0.15) (y := 2.70)
    (lo := 0.01) (hi := 12) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [z])
  rw [e.2.2.1]
  norm_num [mid, rate, z]

end
end Connections.DecreasingArc
