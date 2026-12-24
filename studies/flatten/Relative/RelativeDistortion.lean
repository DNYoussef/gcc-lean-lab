import BaselineDerivative
import Rectangle

set_option autoImplicit false
namespace RelativeDistortion
open BalancedRectangle Real
noncomputable section

def mid (lo hi : Real) := (hi+lo)/2
def err (lo hi : Real) := (hi-lo)/(hi+lo)

theorem midpoint_fit {lo hi z : Real} (hl : 0<lo) (lz : lo<=z) (zh : z<=hi) :
    Rectangle.near z (mid lo hi) (err lo hi) := by
  have den : 0<hi+lo := by linarith
  have prod : err lo hi * mid lo hi = (hi-lo)/2 := by
    unfold err mid
    field_simp [den.ne']
  unfold Rectangle.near
  rw [prod]
  unfold mid
  exact abs_le.mpr (And.intro (by linarith) (by linarith))

theorem extremes_lower {lo hi k e : Real} (hl : 0<lo) (lh : lo<=hi) (hk : 0<k)
    (low : Rectangle.near lo k e) (high : Rectangle.near hi k e) :
    err lo hi <= e := by
  have l := (abs_le.mp low).1
  have h := (abs_le.mp high).2
  have den : 0<hi+lo := by linarith
  apply (mul_le_mul_iff_of_pos_right den).mp
  rw [show err lo hi*(hi+lo)=hi-lo by unfold err; field_simp [den.ne']]
  have outer := mul_le_mul_of_nonneg_left l (le_trans hl.le lh)
  have inner := mul_le_mul_of_nonneg_left h hl.le
  apply (mul_le_mul_iff_of_pos_right hk).mp
  nlinarith only [outer,inner]

def rate (H : Surface) (r s : Real -> Real) (x y : Real) :=
  exp (H x y-r x-s y)

def Fits (B : Rect) (H : Surface) (r s : Real -> Real) (k e : Real) :=
  forall x y, InX B x -> InY B y -> Rectangle.near (rate H r s x y) k e

theorem attained_extremes (B : Rect) (H : Surface) (r s : Real -> Real)
    {xLow yLow xHigh yHigh L k e : Real} (hk : 0<k)
    (lx : InX B xLow) (ly : InY B yLow) (hx : InX B xHigh) (hy : InY B yHigh)
    (fit : Uniform B H r s L)
    (low : H xLow yLow-r xLow-s yLow = -L)
    (high : H xHigh yHigh-r xHigh-s yHigh = L) (alt : Fits B H r s k e) :
    Fits B H r s (mid (exp (-L)) (exp L)) (err (exp (-L)) (exp L)) /\
      err (exp (-L)) (exp L) <= e := by
  have hn : 0<=L := (abs_nonneg _).trans (fit _ _ lx ly)
  constructor
  next =>
    intro x y xi yi
    have b := abs_le.mp (fit x y xi yi)
    exact midpoint_fit (exp_pos _) (Real.exp_le_exp.mpr b.1) (Real.exp_le_exp.mpr b.2)
  next =>
    have lo := alt _ _ lx ly
    have hi := alt _ _ hx hy
    unfold rate at lo hi
    rw [low] at lo
    rw [high] at hi
    exact extremes_lower (exp_pos _) (Real.exp_le_exp.mpr (by linarith)) hk lo hi

def possible (B : Rect) (H : Surface) : Set Real := fun e =>
  Exists fun r : Real -> Real => Exists fun s : Real -> Real =>
    Exists fun k : Real => 0<k /\ Fits B H r s k e

def corners (B : Rect) (H : Surface) : Rectangle.Four :=
  Rectangle.Four.mk (exp (H B.x0 B.y0)) (exp (H B.x0 B.y1))
    (exp (H B.x1 B.y0)) (exp (H B.x1 B.y1))

private theorem posCorners (B : Rect) (H : Surface) : Rectangle.Positive (corners B H) :=
  Rectangle.Positive.mk (exp_pos _) (exp_pos _) (exp_pos _) (exp_pos _)

theorem scale_rate (v p q : Real) : exp (-p)*exp (-q)*exp v = exp (v-p-q) := by
  rw [<- Real.exp_add,<- Real.exp_add]
  congr 1
  ring

theorem physical_rate (F : Surface) (p q : Real -> Real) (x y : Real)
    (nz : Ne (F x y) 0) :
    rate (fun u v => log |F u v|) p q x y =
      exp (-p x)*exp (-q y)*|F x y| := by
  unfold rate
  rw [<- scale_rate,Real.exp_log (abs_pos.mpr nz)]

theorem common_scale {v k e t : Real} (ht : 0<t) :
    Rectangle.near (t*v) (t*k) e <-> Rectangle.near v k e := by
  unfold Rectangle.near
  rw [<- mul_sub,abs_mul,abs_of_pos ht,show e*(t*k)=t*(e*k) by ring]
  exact mul_le_mul_iff_of_pos_left ht

theorem corner_ratio (B : Rect) (H : Surface) :
    Rectangle.ratio (corners B H) = exp (full B H) := by
  unfold Rectangle.ratio corners full inc
  dsimp only
  rw [<- Real.exp_add,<- Real.exp_add,<- Real.exp_sub]
  congr 1
  ring

theorem corner_error (B : Rect) (H : Surface) {L : Real} (hn : 0<=L)
    (hv : full B H = 4*L) :
    Rectangle.leastError (corners B H) = err (exp (-L)) (exp L) := by
  have large : exp (-L) <= exp L := Real.exp_le_exp.mpr (by linarith)
  have rt : Rectangle.root (corners B H) = exp L / exp (-L) := by
    unfold Rectangle.root
    rw [corner_ratio,hv,show 4*L=(L-(-L))+(L-(-L)) by ring,Real.exp_add,
      <- sq,Real.sqrt_sq (exp_pos _).le,Real.exp_sub]
  unfold Rectangle.leastError err
  rw [rt,abs_of_nonneg (sub_nonneg.mpr ((one_le_div (exp_pos _)).mpr large))]
  field_simp [(exp_pos L).ne',(exp_pos (-L)).ne',(add_pos (exp_pos L) (exp_pos (-L))).ne']

theorem optimum (B : Rect) (H : Surface) (r s : Real -> Real) {L : Real}
    (logFit : Uniform B H r s L) (extent : full B H=4*L) :
    Fits B H r s (mid (exp (-L)) (exp L)) (err (exp (-L)) (exp L)) /\
    IsLeast (possible B H) (err (exp (-L)) (exp L)) := by
  have x0 : InX B B.x0 := And.intro le_rfl B.orderedX
  have x1 : InX B B.x1 := And.intro B.orderedX le_rfl
  have y0 : InY B B.y0 := And.intro le_rfl B.orderedY
  have y1 : InY B B.y1 := And.intro B.orderedY le_rfl
  have hn : 0<=L := (abs_nonneg _).trans (logFit _ _ x0 y0)
  have rel : Fits B H r s (mid (exp (-L)) (exp L)) (err (exp (-L)) (exp L)) := by
    intro x y hx hy
    have b := abs_le.mp (logFit x y hx hy)
    exact midpoint_fit (exp_pos _) (Real.exp_le_exp.mpr b.1) (Real.exp_le_exp.mpr b.2)
  refine And.intro rel (And.intro ?_ ?_)
  next => exact Exists.intro r (Exists.intro s (Exists.intro _ (And.intro
    (div_pos (add_pos (exp_pos _) (exp_pos _)) (by norm_num)) rel)))
  next =>
    intro e he
    let p := he.choose
    let q := he.choose_spec.choose
    let k := he.choose_spec.choose_spec.choose
    have hk : 0<k := he.choose_spec.choose_spec.choose_spec.1
    have hf : Fits B H p q k e := he.choose_spec.choose_spec.choose_spec.2
    have hee : 0<=e := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hf _ _ x0 y0)) hk
    by_cases lt : e<1
    next =>
      let M := corners B H
      have cornerFit : Rectangle.Fits (Rectangle.scale M (exp (-p B.x0)) (exp (-p B.x1))
          (exp (-q B.y0)) (exp (-q B.y1))) k e := by
        constructor <;> dsimp [M,corners,Rectangle.scale] <;> rw [scale_rate]
        exact hf _ _ x0 y0
        exact hf _ _ x0 y1
        exact hf _ _ x1 y0
        exact hf _ _ x1 y1
      rw [<- corner_error B H hn extent]
      exact Rectangle.lower_bound M (posCorners B H) (exp_pos _) (exp_pos _)
        (exp_pos _) (exp_pos _) hk hee lt cornerFit
    next =>
      apply le_trans _ (le_of_not_gt lt)
      exact (div_le_one (add_pos (exp_pos _) (exp_pos _))).mpr (by linarith only [exp_pos (-L)])

theorem wide {c : Real} (hc : |c|<=1) (w : Real) :
    let h : Real := 13/10
    let B := PositiveSlack.m4Box h (by norm_num [h])
    let H := logFlux 2
    let L := full B H/4
    Fits B H (fun x => rowPart B H x +
      CertifiedClock.wave B (BaselineDerivative.clock h) (CertifiedClock.m4J h) (32/121) c w x)
      (colPart B H) (mid (exp (-L)) (exp L)) (err (exp (-L)) (exp L)) /\
    IsLeast (possible B H) (err (exp (-L)) (exp L)) := by
  exact optimum _ _ _ _ (BaselineDerivative.wide hc w).1 (by ring)

theorem wide_ratio :
    let B := PositiveSlack.m4Box (13/10) (by norm_num)
    Rectangle.ratio (corners B (logFlux 2)) = 917/341 := by
  norm_num [Rectangle.ratio,corners,PositiveSlack.m4Box,logFlux,flux,Real.exp_log]

end
end RelativeDistortion
#print axioms RelativeDistortion.midpoint_fit
#print axioms RelativeDistortion.extremes_lower
#print axioms RelativeDistortion.scale_rate
#print axioms RelativeDistortion.corner_ratio
#print axioms RelativeDistortion.corner_error
#print axioms RelativeDistortion.optimum
#print axioms RelativeDistortion.wide

#print axioms RelativeDistortion.attained_extremes

#print axioms RelativeDistortion.wide_ratio

#print axioms RelativeDistortion.physical_rate
#print axioms RelativeDistortion.common_scale
