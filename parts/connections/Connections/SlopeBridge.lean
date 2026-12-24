import Connections.ExactChart
import GrossmanKatz.Weighted

/-! A separable equation in cumulative time and a reciprocal state chart. -/
namespace Connections.SlopeBridge

open Set

variable {f z y : Real -> Real} {D : Real -> Prop} {k t : Real}

/-- The state chart cancels the state factor. The remaining derivative
in ordinary time is the clock speed times the constant slope. -/
theorem weighted (u : GK.Weight) (chart : IsExactChart f z D) (ok : D (y t))
    (ode : HasDerivAt y (u t * k * f (y t)) t) :
    u.HasD (fun s => z (y s)) k t := by
  have h := (chart.hasDerivAt _ ok).comp t ode
  have nz := chart.ne_zero _ ok
  rw [show 1 / f (y t) * (u t * k * f (y t)) = u t * k by field_simp] at h
  exact h

/-- An onto primitive permits a global inverse clock. -/
theorem slope (u : GK.Weight) (hu : Function.Surjective u.primitive)
    (chart : IsExactChart f z D) (ok : D (y t))
    (ode : HasDerivAt y (u t * k * f (y t)) t) :
    HasDerivAt (fun v => z (y ((u.primitiveIso hu).symm v))) k (u.primitive t) :=
  (u.hasD_iff_reparam hu).mp (weighted u chart ok ode)

/-- Forward clock readings suffice for reconstruction on a single state branch. -/
theorem endpoint (u : GK.Weight) (chart : IsExactChart f z D)
    (back : Real -> Real) (decode : forall v, D v -> back (z v) = v)
    {a b : Real} (hab : a < b)
    (ok : forall x, Membership.mem (Icc a b) x -> D (y x))
    (ode : forall x, Membership.mem (Icc a b) x -> HasDerivAt y (u x * k * f (y x)) x) :
    back (z (y a) + k * (u.primitive b - u.primitive a)) = y b := by
  let g := fun x => z (y x) - k * u.primitive x
  have zero : forall x, Membership.mem (Icc a b) x -> HasDerivAt g 0 x := by
    intro x hx
    have h : HasDerivAt (fun s => z (y s)) (u x * k) x :=
      weighted u chart (ok x hx) (ode x hx)
    have d := h.sub ((u.hasDerivAt_primitive x).const_mul k)
    rw [show u x * k - k * u x = 0 by ring] at d
    exact d
  have m := exists_hasDerivAt_eq_slope g (fun _ => 0) hab
    (fun t ht => (zero t ht).continuousAt.continuousWithinAt)
    (fun t ht => zero t (Ioo_subset_Icc_self ht))
  have eq := (div_eq_zero_iff.mp m.choose_spec.2.symm).resolve_right (sub_ne_zero.mpr hab.ne')
  dsimp [g] at eq
  rw [show z (y a) + k * (u.primitive b - u.primitive a) = z (y b) by linarith]
  exact decode _ (ok b (right_mem_Icc.mpr hab.le))

end Connections.SlopeBridge
