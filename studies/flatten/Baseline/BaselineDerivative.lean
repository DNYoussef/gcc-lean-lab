import CertifiedClock
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
namespace BaselineDerivative
open BalancedRectangle
noncomputable section

def center (h : Real) := ((1/2:Real)^2+h^2)/2
def gap (h : Real) := (h^2-(1/2:Real)^2)/2
def shifted (h x : Real) := 2*x-center h

def clock (h x : Real) := (shifted h x * CertifiedClock.m4J h x -
  (gap h)^2 * Real.arcosh (shifted h x / gap h))/4

private theorem radicand (h x : Real) :
    (2*x-(1/2:Real)^2)*(2*x-h^2) = (shifted h x)^2-(gap h)^2 := by
  unfold shifted center gap
  ring

def primitive (d s : Real) :=
  (s*Real.sqrt (s^2-d^2)-d^2*Real.arcosh (s/d))/4

theorem primitive_derivative {s d : Real} (hd : 0<d) (hs : d<s) :
    HasDerivAt (primitive d) (Real.sqrt (s^2-d^2)/2) s := by
  have hp : 0 < s^2-d^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hs) (show 0<s+d by linarith)]
  have hroot := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  have harg : 1 < s/d := (one_lt_div hd).mpr hs
  have ratio : Real.sqrt ((s/d)^2-1) = Real.sqrt (s^2-d^2)/d := by
    rw [show (s/d)^2-1 = (s^2-d^2)/d^2 by field_simp [hd.ne']]
    rw [Real.sqrt_div hp.le,Real.sqrt_sq hd.le]
  have dx := hasDerivAt_id' s
  have ds : HasDerivAt (fun t : Real => t^2-d^2) (2*s) s := by
    simpa using (dx.pow 2).sub_const (d^2)
  have dj := ds.sqrt hp.ne'
  have da := (Real.hasDerivAt_arcosh harg).comp s (dx.div_const d)
  rw [ratio] at da
  have de := ((dx.mul dj).sub (da.const_mul (d^2))).div_const 4
  convert de using 1
  field_simp [hd.ne',hroot.ne']
  nlinarith only [hsq]

theorem clock_derivative {h x : Real} (hlo : 1/2<h) (hhi : h<=13/10)
    (xl : 1<=x) (_xh : x<=3/2) : HasDerivAt (clock h) (CertifiedClock.m4J h x) x := by
  have hd : 0<gap h := by
    unfold gap
    nlinarith only [mul_pos (show 0<h-1/2 by linarith) (show 0<h+1/2 by linarith)]
  have used := mul_nonneg (sub_nonneg.mpr hhi) (show 0<=13/10+h by linarith)
  have hs : gap h < shifted h x := by
    unfold gap shifted center
    nlinarith only [used,xl]
  have dt : HasDerivAt (shifted h) 2 x := by
    exact (hasDerivAt_const_mul (x:=x) (2:Real)).sub_const (center h)
  have dj := (primitive_derivative hd hs).comp x dt
  have ident : clock h = Function.comp (primitive (gap h)) (shifted h) := by
    funext t
    unfold clock primitive CertifiedClock.m4J Function.comp
    rw [radicand]
  rw [ident]
  convert dj using 1
  unfold CertifiedClock.m4J
  rw [radicand]
  ring

theorem m4_optimal {h c : Real} (hlo : 1/2<h) (hhi : h<=13/10)
    (hc : |c|<=1) (w : Real) :
    let B := PositiveSlack.m4Box h hlo.le
    Uniform B (logFlux 2) (fun x => rowPart B (logFlux 2) x +
      CertifiedClock.wave B (clock h) (CertifiedClock.m4J h) (32/121) c w x)
      (colPart B (logFlux 2)) (full B (logFlux 2)/4) /\
        IsLeast (feasible B (logFlux 2)) (full B (logFlux 2)/4) :=
  CertifiedClock.m4_optimal hlo.le hhi (clock h)
    (fun _ xl xh => clock_derivative hlo hhi xl xh) hc w

theorem wide {c : Real} (hc : |c|<=1) (w : Real) :
    let h : Real := 13/10
    let B := PositiveSlack.m4Box h (by norm_num [h])
    Uniform B (logFlux 2) (fun x => rowPart B (logFlux 2) x +
      CertifiedClock.wave B (clock h) (CertifiedClock.m4J h) (32/121) c w x)
      (colPart B (logFlux 2)) (full B (logFlux 2)/4) /\
        IsLeast (feasible B (logFlux 2)) (full B (logFlux 2)/4) := by
  exact m4_optimal (h:=13/10) (by norm_num) (by norm_num) hc w

end
end BaselineDerivative

#print axioms BaselineDerivative.primitive_derivative
#print axioms BaselineDerivative.clock_derivative
#print axioms BaselineDerivative.m4_optimal
#print axioms BaselineDerivative.wide
