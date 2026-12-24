import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Newton's method in a chart of the unknown and a chart of the residual. -/
namespace Connections.InverseCharts

variable {U D f V g : Real -> Real} {x du df dv dg : Real}

/-- The next coordinate, before applying an inverse on the required branch. -/
noncomputable def step (u z du df dv : Real) := u - du * z / (dv * df)

/-- Around the seed, g in the new coordinates represents the transformed residual.
Differentiating this identity does not require differentiating the decoder. -/
theorem slope (hu : HasDerivAt U du x) (hf : HasDerivAt f df x)
    (hv : HasDerivAt V dv (f x)) (hg : HasDerivAt g dg (U x))
    (agree : Filter.EventuallyEq (nhds x) (fun t => g (U t)) (fun t => V (f t))) :
    dg * du = dv * df := by
  have h : HasDerivAt (fun t => g (U t)) (dv * df) x :=
    (hv.comp x hf).congr_of_eventuallyEq agree
  exact (hg.comp x hu).unique h

/-- Nonzero dv * df forces both U and g to have nonzero slopes for Newton. -/
theorem newton (hu : HasDerivAt U du x) (hf : HasDerivAt f df x)
    (hv : HasDerivAt V dv (f x)) (hg : HasDerivAt g dg (U x))
    (agree : Filter.EventuallyEq (nhds x) (fun t => g (U t)) (fun t => V (f t)))
    (den : Not (dv * df = 0)) :
    Not (du = 0) /\ Not (dg = 0) /\ step (U x) (V (f x)) du df dv = U x - g (U x) / dg := by
  have h := slope hu hf hv hg agree
  have nz : Not (du = 0) := right_ne_zero_of_mul (h.trans_ne den)
  have hne : Not (dg = 0) := left_ne_zero_of_mul (h.trans_ne den)
  refine And.intro nz (And.intro hne ?_)
  unfold step
  have eq : g (U x) = V (f x) := agree.eq_of_nhds
  rw [eq, <- h]
  field_simp

/-- If the residual in the new variable is affine on the physical bracket,
one legal step reaches the specified root. The seed is strictly interior.
The decoder is required to undo the chart on this bracket only. -/
theorem oneStep {l b q a c : Real}
    (seed : l < x /\ x < b) (root : l <= q /\ q <= b) (zero : f q = 0)
    (decode : forall t, l <= t /\ t <= b -> D (U t) = t)
    (affine : forall t, l <= t /\ t <= b -> V (f t) = a * U t + c)
    (origin : V 0 = 0) (ha : Not (a = 0))
    (hu : HasDerivAt U du x) (nz : Not (du = 0))
    (hf : HasDerivAt f df x) (hv : HasDerivAt V dv (f x)) :
    Not (dv * df = 0) /\ step (U x) (V (f x)) du df dv = U q /\
    D (step (U x) (V (f x)) du df dv) = q := by
  have agree : Filter.EventuallyEq (nhds x) (fun t => a * U t + c) (fun t => V (f t)) := by
    apply Filter.eventually_of_mem (Ioo_mem_nhds seed.1 seed.2)
    intro t ht
    exact (affine t (And.intro ht.1.le ht.2.le)).symm
  have hg : HasDerivAt (fun t : Real => a * t + c) a (U x) := by
    simpa using ((hasDerivAt_id' (U x)).const_mul a).add_const c
  have h := slope hu hf hv hg agree
  have den : Not (dv * df = 0) := h.symm.trans_ne (mul_ne_zero ha nz)
  have next := (newton hu hf hv hg agree den).2.2
  have atRoot := affine q root
  rw [zero, origin] at atRoot
  have hit : step (U x) (V (f x)) du df dv = U q := by
    rw [next]
    field_simp
    linarith
  exact And.intro den (And.intro hit (by rw [hit, decode q root]))

end Connections.InverseCharts
namespace Connections.InverseCharts

noncomputable def curve (t : Real) := t + (1/2 : Real) * t^2
noncomputable def residual (t : Real) := curve t - 4
noncomputable def upper (u : Real) := Real.sqrt (1 + 2*u) - 1
noncomputable def lower (u : Real) := -Real.sqrt (1 + 2*u) - 1

theorem positiveBranch {t : Real} (h : 0 <= t) : upper (curve t) = t := by
  unfold upper curve
  rw [show 1 + 2 * (t + 1/2*t^2) = (t+1)^2 by ring,
    Real.sqrt_sq (by linarith : 0 <= t+1)]
  ring

/-- At seed one in the bracket from zero to three, one transformed step
lands on the requested root two. The unknown chart has derivative two. -/
theorem exampleStep :
    upper (step (curve 1) (residual 1) 2 2 1) = 2 := by
  have h : HasDerivAt curve 2 1 := by
    unfold curve
    convert (hasDerivAt_id' (1:Real)).add (((hasDerivAt_id' (1:Real)).pow 2).const_mul (1/2 : Real)) using 1
    norm_num
  exact (oneStep (x := 1) (l := 0) (b := 3) (q := 2) (a := 1) (c := -4)
    (D := upper) (V := id) (f := residual) (by norm_num) (by norm_num)
    (by norm_num [residual,curve]) (fun _ ht => positiveBranch ht.1)
    (fun _ _ => by simp [residual,sub_eq_add_neg]) rfl (by norm_num) h (by norm_num)
    (h.sub_const 4) (hasDerivAt_id' _)).2.2

/-- The other square root returns an exact zero outside the specified bracket. -/
theorem wrongBranch :
    let z := step (curve 1) (residual 1) 2 2 1
    z = 4 /\ lower z = -4 /\ residual (lower z) = 0 /\ lower z < 0 := by
  have h : Real.sqrt 9 = 3 := by
    rw [show (9:Real) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [lower,step,residual,curve,h]

end Connections.InverseCharts
