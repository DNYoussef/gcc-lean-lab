import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Changing coordinates along an ODE

Assume each component has a differentiable bijection between open sets
with nonzero slope. A path solves y' = f(t,y) exactly when its coordinates
z_i = b_i(y_i) have velocities b_i'(y_i) f_i(t,y). Apply the chain rule.
In reverse, the intermediate value theorem gives continuity of the inverse,
and the nonzero slope lets us differentiate it. For mixed coordinates we
assume a continuous bijection between open sets with continuous inverse
and invertible derivative at the point. For moving coordinates we include
time at speed one, adding the time derivative to the state contribution.
Paths must stay in the relevant sets near the time in question. We do not
treat singular slopes or continuation across a boundary.
This is textbook calculus (standard; no source cited here).
-/

noncomputable section
namespace Connections.Knobs
open Set Function Filter

/-- A continuous injection on an open real set has an inverse continuous
at b x for every x in the set. Either orientation is allowed. -/
theorem scalar_inverse_continuous {D : Set Real} {b : Real -> Real} {x : Real}
    (ho : IsOpen D) (hc : ContinuousOn b D) (hi : InjOn b D) (hx : Membership.mem D x) :
    ContinuousAt (invFunOn b D) (b x) := by
  have hl := hi.leftInvOn_invFunOn
  rw [ContinuousAt, hl hx]
  intro U hu
  -- Fit a compact interval inside the requested neighborhood and the domain.
  apply (exists_Icc_mem_subset_of_mem_nhds (inter_mem hu (ho.mem_nhds hx))).elim
  intro l h
  apply h.elim
  intro r hr
  have hxr := Icc_mem_nhds_iff.mp hr.2.1
  have hlr := (hxr.1.trans hxr.2).le
  have sub : Set.Subset (Icc l r) D := fun _ hz => (hr.2.2 hz).2
  have c := hc.mono sub
  -- In either orientation the interval image contains a neighborhood.
  have hn : Membership.mem (nhds (b x)) (b '' Icc l r) := by
    rcases c.strictMonoOn_of_injOn_Icc' hlr (hi.mono sub) with hm | hm
    . exact mem_of_superset (Icc_mem_nhds (hm (left_mem_Icc.mpr hlr) hr.1 hxr.1)
        (hm hr.1 (right_mem_Icc.mpr hlr) hxr.2)) (intermediate_value_Icc hlr c)
    . exact mem_of_superset (Icc_mem_nhds (hm hr.1 (right_mem_Icc.mpr hlr) hxr.2)
        (hm (left_mem_Icc.mpr hlr) hr.1 hxr.1)) (intermediate_value_Icc' hlr c)
  apply mem_of_superset hn
  intro z hz
  apply hz.elim
  intro w hw
  rw [mem_preimage, <- hw.2, hl (sub hw.1)]
  exact (hr.2.2 hw.1).1

/-- A scalar chart transports a prescribed velocity in both directions.
Only local membership of the path is needed. -/
theorem scalar_chart {D R : Set Real} {b d y : Real -> Real} {t v : Real}
    (ho : IsOpen D) (hr : IsOpen R) (hb : BijOn b D R)
    (hd : forall x, Membership.mem D x -> HasDerivAt b (d x) x)
    (hy : Filter.Eventually (fun s => Membership.mem D (y s)) (nhds t))
    (hn : Ne (d (y t)) 0) :
    Iff (HasDerivAt y v t) (HasDerivAt (fun s => b (y s)) (d (y t) * v) t) := by
  have hx := hy.self_of_nhds
  constructor
  . exact fun h => (hd _ hx).comp t h
  . intro h
    have hl := hb.invOn_invFunOn
    have hc := scalar_inverse_continuous ho
      (fun x h => (hd x h).continuousAt.continuousWithinAt) hb.injOn hx
    -- Differentiate the inverse on the open target.
    have hi := HasDerivAt.of_local_left_inverse hc
      (show HasDerivAt b (d (y t)) (invFunOn b D (b (y t))) by rw [hl.1 hx]; exact hd _ hx)
      hn (by filter_upwards [hr.mem_nhds (hb.mapsTo hx)] with z hz using hl.2 hz)
    have k := hi.comp t h
    have eq : 1 / d (y t) * (d (y t) * v) = v := by field_simp
    rw [one_div] at eq
    rw [eq] at k
    exact k.congr_of_eventuallyEq (hy.mono fun _ hs => (hl.1 hs).symm)

/-- Each component may use a different chart and domain. The coupled field is
evaluated on the entire decoded vector, with no independence assumption. -/
theorem component_chart {I : Type*} [Fintype I] {D R : I -> Set Real}
    {b d : I -> Real -> Real} {y : Real -> I -> Real} (f : Real -> (I -> Real) -> I -> Real)
    (t : Real) (ho : forall i, IsOpen (D i)) (hr : forall i, IsOpen (R i))
    (hb : forall i, BijOn (b i) (D i) (R i))
    (hd : forall i x, Membership.mem (D i) x -> HasDerivAt (b i) (d i x) x)
    (hn : forall i x, Membership.mem (D i) x -> Ne (d i x) 0)
    (hy : forall i, Filter.Eventually (fun s => Membership.mem (D i) (y s i)) (nhds t)) :
    Iff (HasDerivAt y (f t (y t)) t)
      (HasDerivAt (fun s i => b i (y s i))
        (fun i => d i (y t i) * f t (fun j => invFunOn (b j) (D j) (b j (y t j))) i) t) := by
  -- Decode all components before applying the scalar result.
  have e : (fun j => invFunOn (b j) (D j) (b j (y t j))) = y t :=
    funext fun j => (hb j).invOn_invFunOn.1 (hy j).self_of_nhds
  rw [e, hasDerivAt_pi, hasDerivAt_pi]
  exact forall_congr' fun i => scalar_chart (y := fun s => y s i)
    (ho i) (hr i) (hb i) (hd i) (hy i) (hn i _ (hy i).self_of_nhds)

/-- An arbitrary path in the targets solves the transformed system exactly
when its decoded path solves the original one. -/
theorem component_chart_decode {I : Type*} [Fintype I] {D R : I -> Set Real}
    {b d : I -> Real -> Real} {z : Real -> I -> Real} (f : Real -> (I -> Real) -> I -> Real)
    (t : Real) (ho : forall i, IsOpen (D i)) (hr : forall i, IsOpen (R i))
    (hb : forall i, BijOn (b i) (D i) (R i))
    (hd : forall i x, Membership.mem (D i) x -> HasDerivAt (b i) (d i x) x)
    (hn : forall i x, Membership.mem (D i) x -> Ne (d i x) 0)
    (hz : forall i, Filter.Eventually (fun s => Membership.mem (R i) (z s i)) (nhds t)) :
    Iff (HasDerivAt (fun s i => invFunOn (b i) (D i) (z s i))
          (f t (fun j => invFunOn (b j) (D j) (z t j))) t)
      (HasDerivAt z (fun i => d i (invFunOn (b i) (D i) (z t i)) *
          f t (fun j => invFunOn (b j) (D j) (z t j)) i) t) := by
  -- Decoding stays in the domains near t.
  have hy : forall i, Filter.Eventually
      (fun s => Membership.mem (D i) (invFunOn (b i) (D i) (z s i))) (nhds t) :=
    fun i => (hz i).mono fun s hs => invFunOn_mem ((hb i).surjOn hs)
  have h := component_chart (y := fun s i => invFunOn (b i) (D i) (z s i)) f t ho hr hb hd hn hy
  have e : forall j, b j (invFunOn (b j) (D j) (z t j)) = z t j :=
    fun j => (hb j).invOn_invFunOn.2 (hz j).self_of_nhds
  simp only [e] at h
  -- Re-encoding gives back the entire path near t.
  have ev : Filter.EventuallyEq (nhds t) (fun s i => b i (invFunOn (b i) (D i) (z s i))) z := by
    filter_upwards [Filter.eventually_all.mpr hz] with s hs
    funext i
    exact (hb i).invOn_invFunOn.2 (hs i)
  rw [h]
  exact Iff.intro (fun k => k.congr_of_eventuallyEq ev.symm) (fun k => k.congr_of_eventuallyEq ev)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [NormedAddCommGroup F] [NormedSpace Real F] {y : Real -> E} {t : Real}

/-- An open chart with invertible derivative transports even a velocity
mixing all coordinates. Take the velocity to be the field at the decoded point. -/
theorem mixed_chart (b : OpenPartialHomeomorph E F) (L : ContinuousLinearEquiv (RingHom.id Real) E F)
    (v : E) (hb : HasFDerivAt b L.toContinuousLinearMap (y t))
    (hy : Filter.Eventually (fun s => Membership.mem b.source (y s)) (nhds t)) :
    Iff (HasDerivAt y v t) (HasDerivAt (fun s => b (y s)) (L v) t) := by
  constructor
  . exact fun h => hb.comp_hasDerivAt t h
  . intro h
    -- The inverse derivative cancels L, and the paths agree locally.
    have hx := hy.self_of_nhds
    have hi := b.hasFDerivAt_symm (f' := L) (b.map_source hx)
      (by rw [b.left_inv hx]; exact hb)
    have k := hi.comp_hasDerivAt t h
    rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at k
    exact k.congr_of_eventuallyEq (hy.mono fun _ hs => (b.left_inv hs).symm)

/-- Joint differentiability suffices for the moving chart formula. The two
terms are the time partial and the state derivative applied to the field. -/
theorem moving_forward {b : Prod Real E -> F} {L : ContinuousLinearMap (RingHom.id Real) (Prod Real E) F}
    {v : E} (hb : HasFDerivAt b L (t, y t)) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => b (s, y s)) (L (1, 0) + L (0, v)) t := by
  rw [<- map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact hb.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hy)

/-- If the joint chart keeps time fixed and has invertible derivative,
the moving chart formula is reversible along paths inside its source. -/
theorem moving_chart (b : OpenPartialHomeomorph (Prod Real E) (Prod Real F))
    (L : ContinuousLinearEquiv (RingHom.id Real) (Prod Real E) (Prod Real F)) (v : E)
    (hb : HasFDerivAt b L.toContinuousLinearMap (t, y t))
    (ht : forall p, Membership.mem b.source p -> (b p).1 = p.1)
    (hy : Filter.Eventually (fun s => Membership.mem b.source (s, y s)) (nhds t)) :
    Iff (HasDerivAt y v t) (HasDerivAt (fun s => (b (s, y s)).2)
      ((L (1, 0)).2 + (L (0, v)).2) t) := by
  -- Identify the first row of the derivative using a straight line.
  let w := fun s : Real => (s, y t + HSMul.hSMul (s - t) v)
  have hw : HasDerivAt w (1, v) t := by
    simpa using (hasDerivAt_id' t).prodMk
      ((((hasDerivAt_id' t).sub_const t).smul_const v).const_add (y t))
  have he : w t = (t, y t) := by simp [w]
  have hbw := hb.comp_hasDerivAt_of_eq t hw he.symm
  have h1 : (L (1, v)).1 = 1 := by
    have hf : HasDerivAt (fun s => (b (w s)).1) (L (1, v)).1 t := hbw.fst
    apply hf.unique
    apply (hasDerivAt_id' t).congr_of_eventuallyEq
    filter_upwards [hw.continuousAt.eventually (b.open_source.eventually_mem
      (show Membership.mem b.source (w t) by rw [he]; exact hy.self_of_nhds))] with s hs
    exact ht _ hs
  have e : L (1, 0) + L (0, v) = L (1, v) := by
    rw [<- map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [<- Prod.snd_add, e]
  have h := mixed_chart (y := fun s => (s, y s)) b L (1, v) hb hy
  constructor
  . exact fun hd => (h.mp ((hasDerivAt_id' t).prodMk hd)).snd
  . intro hd
    have htime : HasDerivAt (fun s => (b (s, y s)).1) (L (1, v)).1 t := by
      rw [h1]
      exact (hasDerivAt_id' t).congr_of_eventuallyEq (hy.mono fun _ hs => ht _ hs)
    exact (h.mpr (htime.prodMk hd)).snd

end Connections.Knobs
