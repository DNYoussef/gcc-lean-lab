import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Carse.Expansion

-- This is the stipulated cubic contest, with exact decimal constants.
-- A share f strictly below the cutoff deters the specified cartel deviation.
-- No conclusion about other coalitions or real technology follows.
noncomputable def cutoff (m t f : Real) :=
  0.12 + (1 - 0.975*27 / (27 + (m*(f + t*(1-f)))^3)) * 2.2

-- Same units as the three-peer expansion chart. The loss of 1.2
-- is a multiple of one peer's share. No substitutes after exit.
theorem payoffIff (m t f : Real) :
    let P := 0.975*27 / (27 + (m*(f + t*(1-f)))^3)
    (P - (1-P)*1.2)/3 < (1-f)/3 + 0.04 <-> f < cutoff m t f := by
  unfold cutoff
  dsimp
  constructor <;> intro h <;> linarith

theorem zero_retention_examples :
    0.10 < cutoff 2.8 0 0.10 /\
    cutoff 2.8 0 0.50 < 0.50 /\
    0.98 < cutoff 2.8 0 0.98 := by
  norm_num [cutoff]

-- Multiply by the positive contest denominator. The residual is a quartic.
private theorem strict_of_surplus (m t f : Real)
    (power : 0 <= (m*(f+t*(1-f)))^3)
    (surplus : 0 < (2.32-f)*(m*(f+t*(1-f)))^3 + 4.725 - 27*f) :
    f < cutoff m t f := by
  let r := (m*(f+t*(1-f)))^3
  have pos : 0 < 27 + r := by unfold r; linarith
  have cancel : 0.975*27 / (27+r) * (27+r) = 0.975*27 := by field_simp
  apply lt_of_mul_lt_mul_right _ pos.le
  unfold cutoff
  unfold r at *
  linarith only [surplus, cancel]

-- The tangent to the cube at f = 1/8 gives a lower bound throughout [0,1].
-- Thus positive retention is not necessary for all-share deterrence.
theorem scale_eight_no_tithe (f : Real) (lo : 0 <= f) (hi : f <= 1) :
    f < cutoff 8 0 f := by
  apply strict_of_surplus
  . exact pow_nonneg (by simp; linarith) _
  . have fourth : f^4 <= f^3 := pow_le_pow_of_le_one lo hi (by decide)
    have tangent := mul_nonneg (sq_nonneg (8*f-1)) (show 0 <= 8*f+2 by linarith)
    linarith only [lo, fourth, tangent]

-- At smaller scale a 35 percent retention also covers the full interval.
-- Bound the negative quartic by a negative quadratic, then complete the square.
theorem scale_two_point_eight_retention (f : Real) (lo : 0 <= f) (hi : f <= 1) :
    f < cutoff 2.8 0.35 f := by
  apply strict_of_surplus
  . exact pow_nonneg (by linarith) _
  . have fourth : f^4 <= f^2 := pow_le_pow_of_le_one lo hi (by decide)
    linarith only [lo, fourth, pow_nonneg lo 3, sq_nonneg f, sq_nonneg (f-0.7)]

end Carse.Expansion
