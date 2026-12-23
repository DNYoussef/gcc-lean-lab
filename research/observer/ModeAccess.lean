import Translation

/-! Visibility in the even sector of the conditional states in
Bruschi et al. Eq. (71). The interpolation is a modeling choice. -/
set_option autoImplicit false
noncomputable section
namespace Observer.ModeAccess
open Acceleration DualReading Translation

/-- Reduce the off-diagonal entry while retaining every occupation. -/
def attenuate (v : Prob) (E : Effect) : Effect where
  f := E.f
  z := v.val * E.z
  valid a b := by
    have h := E.valid a b
    have k := E.valid a (-b)
    rw [neg_sq] at k
    have l := sub_nonneg.mpr v.property.2
    have r := add_nonneg zero_le_one v.property.1
    unfold form at *
    constructor
    . linarith only [mul_nonneg r h.1, mul_nonneg l k.1]
    . linarith only [mul_le_mul_of_nonneg_left h.2 r,mul_le_mul_of_nonneg_left k.2 l]

private def diagonal (f : Fin 4 -> Prob) : Effect where
  f := f
  z := 0
  valid a b := by
    simp only [form,mul_zero,zero_mul,add_zero]
    exact And.intro (add_nonneg (mul_nonneg (sq_nonneg _) (f 0).property.1)
      (mul_nonneg (sq_nonneg _) (f 3).property.1))
      (add_le_add (mul_le_of_le_one_right (sq_nonneg _) (f 0).property.2)
      (mul_le_of_le_one_right (sq_nonneg _) (f 3).property.2))

private theorem projector (x y : Real) (h : 0 < x^2+y^2) :
    Exists fun E : Effect => form E.f E.z x y = x^2+y^2 /\
      form E.f E.z y (-x) = 0 /\ (E.f 1).val = 0 /\ (E.f 2).val = 1 := by
  let f : Fin 4 -> Prob := ![
    Subtype.mk (x^2/(x^2+y^2)) (And.intro (div_nonneg (sq_nonneg _) h.le)
      ((div_le_one h).mpr (by nlinarith))),lo,hi,
    Subtype.mk (y^2/(x^2+y^2)) (And.intro (div_nonneg (sq_nonneg _) h.le)
      ((div_le_one h).mpr (by nlinarith)))]
  let z := x*y/(x^2+y^2)
  have value (a b : Real) : form f z a b = (x*a+y*b)^2/(x^2+y^2) := by
    simp [form,f,z]
    field_simp
    ring
  have valid (a b : Real) : 0 <= form f z a b /\ form f z a b <= a^2+b^2 := by
    rw [value]
    refine And.intro (div_nonneg (sq_nonneg _) h.le) ?_
    apply le_of_mul_le_mul_right _ h
    field_simp
    nlinarith only [sq_nonneg (x*b-y*a)]
  refine Exists.intro (Effect.mk f z valid) (And.intro ?_ (And.intro ?_ (And.intro rfl rfl)))
  . change form f z x y = _
    rw [value]
    field_simp
  . change form f z y (-x) = _
    rw [value,show x*y+y*(-x) = 0 by ring]
    simp

variable (m : Mode) (v : Prob)

def cross := -2*v.val*Real.sqrt (A m)*Real.sqrt (B m)
def radius := Real.sqrt ((B m-A m)^2+(cross m v)^2)
def best := (D m + radius m v)/2

private theorem expansion (E : Effect) :
    2*gain m (attenuate v E) =
    (2*m.t*q m-D m)*((E.f 0).val+(E.f 3).val) +
    (B m-A m)*((E.f 0).val-(E.f 3).val) + 2*cross m v*E.z -
    2*m.t*q m*(E.f 1).val + 2*(D m-m.t*q m)*(E.f 2).val := by
  simp [gain,gap,attenuate,cross,mean,vacuum,particle,Fin.sum_univ_succ,D,A,B,q]
  ring

private theorem spectral (d c s : Real) (h : s^2 = d^2+c^2) (E : Effect) :
    form E.f E.z (s+d) c =
      (s+d)*(s*((E.f 0).val+(E.f 3).val)+d*((E.f 0).val-(E.f 3).val)+2*c*E.z) /\
    form E.f E.z c (-(s+d)) =
      (s+d)*(s*((E.f 0).val+(E.f 3).val)-d*((E.f 0).val-(E.f 3).val)-2*c*E.z) := by
  unfold form
  constructor <;> linarith only [congrArg (fun u => u * (E.f 0).val) h,
    congrArg (fun u => u * (E.f 3).val) h]

private theorem limits :
    0 <= m.t*q m /\ 0 <= D m-m.t*q m /\
    |2*m.t*q m-D m| <= |B m-A m| := by
  have t : 0 <= m.t := by linarith [m.thermal]
  refine And.intro (mul_nonneg t (sub_nonneg.mpr m.cold)) (And.intro ?_ ?_)
  . unfold D A B q
    linarith [sq_nonneg (1-m.t),mul_nonneg (show 0 <= 2*m.t-1 by linarith [m.thermal]) m.left]
  . rw [show 2*m.t*q m-D m = (2*m.t-1)*(B m-A m) by unfold D A B q; ring,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [m.thermal,m.cold]))

private theorem zero_cross (h : cross m v = 0) : best m v = max (A m) (B m) := by
  simp [best,radius,h,D,Real.sqrt_sq_eq_abs]
  rcases le_total (A m) (B m) with l|l
  . rw [max_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
    ring
  . rw [max_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
    ring

theorem optimum :
    (forall E, gain m (attenuate v E) <= best m v) /\
    Exists fun E => gain m (attenuate v E) = best m v := by
  by_cases h : cross m v = 0
  . have same (E : Effect) : gain m (attenuate v E) = gap m E.f := by
      simp only [gain,attenuate]
      unfold cross at h
      linarith only [congrArg (fun x => x*E.z) h]
    rw [zero_cross m v h]
    simp_rw [same]
    refine And.intro (fun E => occupation m E.f) ?_
    rcases le_total (A m) (B m) with l|l
    . rw [max_eq_right l]
      exact Exists.intro (diagonal absent) (counts m).2
    . rw [max_eq_left l]
      exact Exists.intro (diagonal count) (counts m).1
  let s := radius m v
  let d := B m-A m
  let c := cross m v
  have sq : s^2 = d^2+c^2 := Real.sq_sqrt (by positivity)
  have hs : |d| < s := by
    have z : 0 <= s := Real.sqrt_nonneg _
    nlinarith only [z,sq,sq_pos_of_ne_zero (show Ne c 0 from h),sq_abs d]
  have hp := (abs_nonneg d).trans_lt hs
  have hx : 0 < s+d := by linarith only [(abs_lt.mp hs).1]
  have norm : (s+d)^2+c^2 = (s+d)*(2*s) := by linarith only [sq]
  have lim := limits m
  have bd := abs_le.mp (lim.2.2.trans hs.le)
  unfold best
  constructor
  . intro E
    have i := (E.valid (s+d) c).2
    have j := (E.valid c (-(s+d))).1
    rw [(spectral d c s sq E).1,norm] at i
    rw [(spectral d c s sq E).2] at j
    have r := le_of_mul_le_mul_left i hx
    have l := nonneg_of_mul_nonneg_right j hx
    have y := mul_nonneg lim.1 (E.f 1).property.1
    have z := mul_le_of_le_one_right lim.2.1 (E.f 2).property.2
    have g := expansion m v E
    rcases le_total ((E.f 0).val+(E.f 3).val) 1 with a|a
    . have b := mul_le_of_le_one_right (sub_nonneg.mpr bd.1) a
      dsimp [s,d,c] at l b
      linarith only [l,b,g,y,z]
    . have b := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr bd.2)
      dsimp [s,d,c] at r b
      linarith only [r,b,g,y,z]
  . cases projector (s+d) c (by rw [norm]; positivity)
    rename_i E e
    have i := e.1
    have j := e.2.1
    rw [(spectral d c s sq E).1,norm] at i
    rw [(spectral d c s sq E).2] at j
    have r := (mul_right_inj' hx.ne').mp i
    have l := (mul_eq_zero.mp j).resolve_left hx.ne'
    have tr : (E.f 0).val+(E.f 3).val = 1 := by
      apply (mul_right_inj' hp.ne').mp
      linarith only [r,l]
    refine Exists.intro E ?_
    have g := expansion m v E
    rw [tr,e.2.2.1,e.2.2.2] at g
    rw [tr] at r
    dsimp [s,d,c] at r
    linarith only [g,r]

theorem formula : best m v =
    (D m + Real.sqrt ((B m-A m)^2+4*v.val^2*A m*B m))/2 := by
  have a : 0 <= A m := mul_nonneg (by linarith [m.thermal]) m.left
  have b : 0 <= B m := mul_nonneg (sub_nonneg.mpr m.cold) (sub_nonneg.mpr m.right)
  unfold best radius cross
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt a,Real.sq_sqrt b]
  norm_num

theorem endpoints : best m lo = max (A m) (B m) /\ best m hi = D m := by
  constructor
  . exact zero_cross m lo (by simp [cross,lo])
  . cases (optimum m hi).2
    rename_i E e
    have a := coherent_bound m (attenuate hi E)
    cases coherent_best m
    rename_i F f
    have b := (optimum m hi).1 F
    have eq : attenuate hi F = F := by cases F; simp [hi,attenuate]
    rw [eq,f] at b
    exact le_antisymm (e.symm.trans_le a) b

theorem premium : best m hi - best m lo = min (A m) (B m) := by
  rw [(endpoints m).1,(endpoints m).2,D]
  linarith only [min_add_max (A m) (B m)]

theorem strictly_better (a : 0 < A m) (b : 0 < B m) (w : Prob) (h : v.val < w.val) :
    best m v < best m w := by
  rw [formula,formula]
  have g := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (show v.val^2 < w.val^2 by nlinarith [v.property.1])
      (by norm_num : (0 : Real) < 4)) a) b
  have r := Real.sqrt_lt_sqrt (show 0 <= (B m-A m)^2+4*v.val^2*A m*B m by positivity)
    (add_lt_add_right g ((B m-A m)^2))
  linarith

/-- The mixed right-mode benchmark of Omkar et al., Eq. (25). -/
theorem right_mode (hu : m.u = 1) :
    best m v = gap m count /\ best m v = m.t /\
    (mean (vacuum m) count + mean (particle m) count)/2 = 1-m.t/2 := by
  rw [(counts m).1,formula]
  have h : 0 <= m.t := by linarith [m.thermal]
  simp [mean,vacuum,particle,count,Fin.sum_univ_succ,lo,hi,D,A,B,q,hu,
    Real.sqrt_sq_eq_abs,abs_of_nonneg h]
  ring

theorem balanced (ht : m.t = 1/2) (hu : m.u = 1/2) :
    best m v = (1+v.val)/4 := by
  rw [formula]
  have r : (B m-A m)^2+4*v.val^2*A m*B m = (v.val/2)^2 := by
    unfold A B q
    rw [hu,ht]
    ring
  rw [r,Real.sqrt_sq (div_nonneg v.property.1 (by norm_num))]
  unfold D A B q
  rw [hu,ht]
  ring

end Observer.ModeAccess
