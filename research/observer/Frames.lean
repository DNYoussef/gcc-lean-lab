import Synergetics.GyroHigherBoost

/-! Special relativity in units with light speed one. Events enter through
their difference. A boost changes frame; moving the reception event
changes which records can be available. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Frames
open Synergetics.GyroHigher

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]

def future (d : Prod Real E) : Prop := 0 <= d.1 /\ 0 <= lorentz d d

def reaches (source receiver : Prod Real E) : Prop := future (receiver - source)

private theorem future_boost (v : Ball E) {d : Prod Real E} (h : future d) :
    future (boost v d) := by
  have hh := h.2
  rw [lorentz,real_inner_self_eq_norm_sq] at hh
  have b : Norm.norm d.2 <= d.1 := by nlinarith [h.1,norm_nonneg d.2]
  have a := (abs_le.mp (abs_real_inner_le_norm v.val d.2)).1
  refine And.intro ?_ (by rw [boost_lorentz]; exact h.2)
  rw [boost_val]
  apply mul_nonneg (gamma_pos v).le
  linarith [mul_le_mul_of_nonneg_right (ball_norm v).le (norm_nonneg d.2)]

theorem frame_invariant (v : Ball E) (a b : Prod Real E) :
    reaches (boost v a) (boost v b) <-> reaches a b := by
  unfold reaches
  rw [<- map_sub]
  constructor
  . intro h
    have back := future_boost (opposite v) h
    rw [boost_inverse] at back
    exact back
  . exact future_boost v

/-- Choose an allowed velocity with specified spatial projection. -/
private theorem along (x : E) (r : Real) (h : r^2 < Norm.norm x ^ 2) :
    Exists fun v : Ball E => inner Real v.val x = r := by
  have pos : 0 < Norm.norm x ^ 2 := lt_of_le_of_lt (sq_nonneg _) h
  have nz : Ne (Norm.norm x) 0 := by intro eq; rw [eq] at pos; norm_num at pos
  let u := HSMul.hSMul (r / Norm.norm x ^ 2) x
  have inside : inner Real u u < 1 := by
    unfold u
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have eq : r / Norm.norm x ^ 2 * Norm.norm x ^ 2 = r := by field_simp [nz]
    rw [eq,div_mul_eq_mul_div,<- sq]
    exact (div_lt_one pos).mpr h
  refine Exists.intro (Subtype.mk u inside) ?_
  change inner Real u x = r
  unfold u
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp [nz]

/-- Every spacelike separation admits opposite temporal orderings
and a simultaneous frame. -/
theorem spacelike (d : Prod Real E) (h : lorentz d d < 0) :
    (Exists fun u : Ball E => (boost u d).1 < 0) /\
    (Exists fun v : Ball E => (boost v d).1 = 0) /\
    (Exists fun w : Ball E => 0 < (boost w d).1) := by
  rw [lorentz,real_inner_self_eq_norm_sq] at h
  have both : -Norm.norm d.2 < d.1 /\ d.1 < Norm.norm d.2 := by
    constructor <;> nlinarith [norm_nonneg d.2]
  have take (r : Real) (hr : -Norm.norm d.2 < r) (hr' : r < Norm.norm d.2) :
      Exists fun v : Ball E => inner Real v.val d.2 = r :=
    along _ _ (by nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hr')])
  constructor
  . have z := take ((-Norm.norm d.2-d.1)/2) (by linarith) (by linarith)
    cases z
    rename_i u hu
    refine Exists.intro u ?_
    rw [boost_val]
    exact mul_neg_of_pos_of_neg (gamma_pos u) (by linarith)
  constructor
  . have z := take (-d.1) (by linarith) (by linarith)
    cases z
    rename_i v hv
    refine Exists.intro v ?_
    rw [boost_val]
    dsimp only
    rw [hv,add_neg_cancel,mul_zero]
  . have z := take ((Norm.norm d.2-d.1)/2) (by linarith) (by linarith)
    cases z
    rename_i w hw
    refine Exists.intro w ?_
    rw [boost_val]
    exact mul_pos (gamma_pos w) (by linarith)

/-- All frame clocks agree on weak order exactly for future-causal
displacements, including the zero displacement. -/
theorem all_clocks (a b : Prod Real E) :
    reaches a b <-> forall v : Ball E, (boost v a).1 <= (boost v b).1 := by
  constructor
  . intro h v
    have t := ((frame_invariant v a b).mpr h).1
    exact sub_nonneg.mp t
  . intro h
    have time (v : Ball E) : 0 <= (boost v (b-a)).1 := by
      rw [map_sub]
      exact sub_nonneg.mpr (h v)
    constructor
    . have z := time origin
      rw [boost_val] at z
      dsimp only at z
      have k := nonneg_of_mul_nonneg_right z (gamma_pos origin)
      simpa [origin] using k
    . by_contra! neg
      have back := (spacelike _ neg).1
      cases back
      rename_i v hv
      exact (not_lt.mpr (time v)) hv

/-- Universal sign agreement misses the physical scale. -/
theorem rescale (k : Real) (hk : 0 < k) (d : Prod Real E) :
    (future (k*d.1,HSMul.hSMul k d.2) <-> future d) /\
    lorentz (k*d.1,HSMul.hSMul k d.2) (k*d.1,HSMul.hSMul k d.2) =
      k^2 * lorentz d d := by
  have h : lorentz (k*d.1,HSMul.hSMul k d.2) (k*d.1,HSMul.hSMul k d.2) =
      k^2 * lorentz d d := by
    simp only [lorentz,real_inner_smul_left,real_inner_smul_right]
    ring
  refine And.intro ?_ h
  unfold future
  rw [h]
  exact and_congr (mul_nonneg_iff_of_pos_left hk)
    (mul_nonneg_iff_of_pos_left (pow_pos hk 2))

theorem light_cone (d : Prod Real E) : future d <-> Norm.norm d.2 <= d.1 := by
  unfold future lorentz
  rw [real_inner_self_eq_norm_sq]
  constructor
  . intro h
    nlinarith [norm_nonneg d.2,h.1,h.2]
  . intro h
    exact And.intro ((norm_nonneg _).trans h) (by nlinarith [norm_nonneg d.2])

/-- At rest at the origin, the observer's earliest possible receipt time
and latest possible emission time determine both range and event time.
Assumes ideal radial light signals and immediate reflection. -/
theorem radar (p : Prod Real E) (a b : Real)
    (emit : forall t, reaches (t,0) p <-> t <= a)
    (recv : forall t, reaches p (t,0) <-> b <= t) :
    (a+b)/2 = p.1 /\ (b-a)/2 = Norm.norm p.2 := by
  simp only [reaches,light_cone,Prod.snd_sub,Prod.fst_sub,sub_zero,zero_sub,norm_neg] at emit recv
  have l := (emit a).mpr le_rfl
  have r := (recv b).mpr le_rfl
  have v := (emit (p.1 - Norm.norm p.2)).mp (by linarith)
  have w := (recv (p.1 + Norm.norm p.2)).mp (by linarith)
  constructor <;> linarith

end Observer.Frames

#print axioms Observer.Frames.frame_invariant
#print axioms Observer.Frames.spacelike
#print axioms Observer.Frames.all_clocks
#print axioms Observer.Frames.rescale
#print axioms Observer.Frames.light_cone
#print axioms Observer.Frames.radar
