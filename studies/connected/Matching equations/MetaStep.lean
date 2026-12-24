import GrossmanKatz.Meta
import GrossmanKatz.Weighted

/- The query reports one noisy integrated change, shared by the two
   predictors. Both slopes and both positive continuous weights are exact. -/
namespace MetaStep
open GK
noncomputable section

def profile (u : Weight) (a d K x : Real) := d + 2*K*u.mass a x

private theorem continuous_profile (u : Weight) (a d K : Real) :
    Continuous (profile u a d K) := by
  change Continuous (fun x => d + 2*K*u.mass a x)
  simp only [Weight.mass_eq]
  exact continuous_const.add (continuous_const.mul (u.continuous_primitive.sub continuous_const))

/-- The correction by v realizes the prescribed meta-derivative globally. -/
theorem witness (u v : Weight) (a d K : Real) :
    Exists fun f : Real -> Real => forall x, GK.Meta.HasD u v f (profile u a d K x) x := by
  let g := fun x => profile u a d K x / v x
  have hg : Continuous g := (continuous_profile u a d K).div v.cont (fun x => (v.pos x).ne')
  let f := u.integral g a
  have hd (x : Real) : HasDerivAt f (u x * g x) x := u.firstFTC hg a x
  have smooth : GK.Meta.SmoothOn f Set.univ :=
    And.intro (fun y _ => (hd y).differentiableAt)
      ((u.cont.mul hg).continuousOn.congr (fun y _ => (hd y).deriv))
  refine Exists.intro f (fun x => (GK.Meta.hasD_iff u v).mpr (And.intro
    (Exists.intro Set.univ (And.intro isOpen_univ (And.intro (Set.mem_univ x) smooth))) ?_))
  rw [GK.Meta.D, (hd x).deriv]
  unfold g
  have hu := u.pos x
  have hv := v.pos x
  field_simp

variable {u v : Weight} {a b d K e g : Real} {f : Real -> Real}

/-- Weighted calculus uses ordinary endpoint increments. -/
theorem weighted_change (h : forall x, u.HasD f (profile u a d K x) x) (b : Real) :
    f b - f a = d*u.mass a b + K*(u.mass a b)^2 := by
  let F := fun x => d*u.mass a x + K*(u.mass a x)^2
  have hd (x : Real) : u.HasD F (profile u a d K x) x := by
    have m : HasDerivAt (u.mass a) (u x) x := by
      have eq : u.mass a = fun z => u.primitive z - u.primitive a := funext (u.mass_eq a)
      rw [eq]
      exact (u.hasDerivAt_primitive x).sub_const _
    unfold Weight.HasD
    convert (m.const_mul d).add ((m.pow 2).const_mul K) using 1
    simp only [profile]
    ring
  have hc := (continuous_profile u a d K).continuousOn (s := Set.uIcc a b)
  rw [<- u.secondFTC (fun x _ => h x) hc, u.secondFTC (fun x _ => hd x) hc]
  simp [F]

/-- With the second weight, measured change replaces the endpoint difference. -/
theorem measured_change (h : forall x, GK.Meta.HasD u v f (profile u a d K x) x) (b : Real) :
    GK.Meta.change v f a b = d*u.mass a b + K*(u.mass a b)^2 := by
  have hc := continuous_profile u a d K
  rw [<- GK.Meta.secondFTC_of_hasD u v (fun x _ => h x)]
  have eq := weighted_change (fun x => u.firstFTC hc a x) b
  simpa [Weight.integral] using eq

theorem unit_output (h : forall x, GK.Meta.HasD u Weight.unit f (profile u a d K x) x)
    (b : Real) : GK.Meta.change Weight.unit f a b = f b - f a := by
  apply GK.Meta.change_unit
  have hd (x : Real) : deriv f x = u x * profile u a d K x := by
    have e := (h x).value
    change 1 * deriv f x / u x = _ at e
    rw [one_mul, div_eq_iff (u.pos x).ne'] at e
    exact e.trans (mul_comm _ _)
  exact And.intro (fun x _ => ((GK.Meta.hasD_iff u Weight.unit).mp (h x)).1.diff)
    ((u.cont.mul (continuous_profile u a d K)).continuousOn.congr (fun x _ => hd x))

def Wins (u v : Weight) (f : Real -> Real) (a b d g e : Real) : Prop :=
  forall noise : Real, abs noise <= e ->
    let y := GK.Meta.change v f a b + noise
    abs (y - GK.Meta.change v (GK.Meta.uniform u v d 0) a b) <
      abs (y - GK.Meta.change v (GK.Meta.uniform u v (d+g) 0) a b)

theorem step_iff (h : forall x, GK.Meta.HasD u v f (profile u a d K x) x)
    (hg : 0 < g) (he : 0 <= e) (hm : 0 < u.mass a b) :
    Wins u v f a b d g e <-> e < g*u.mass a b/2 - K*(u.mass a b)^2 := by
  have pos := mul_pos hg hm
  simp only [Wins, measured_change h, GK.Meta.change_uniform, <- sq_lt_sq]
  constructor
  . intro win
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [win e (abs_of_nonneg he).le]
  intro margin noise hn
  have lt : noise < g*u.mass a b/2 - K*(u.mass a b)^2 :=
    lt_of_le_of_lt (abs_le.mp hn).2 margin
  linarith only [mul_lt_mul_of_pos_left lt pos]

theorem margin (hK : 0 < K) (g m : Real) :
    g*m/2 - K*m^2 = g^2/(16*K) - K*(m - g/(4*K))^2 := by
  field_simp
  ring

theorem quarter_iff (h : forall x, GK.Meta.HasD u v f (profile u a d K x) x)
    (hK : 0 < K) (hg : 0 < g) (he : 0 <= e) (hit : u.mass a b = g/(4*K)) :
    Wins u v f a b d g e <-> e < g^2/(16*K) := by
  have hm : 0 < u.mass a b := by rw [hit]; positivity
  rw [step_iff h hg he hm, margin hK, hit, sub_self]
  simp

theorem possible_iff (h : forall x, GK.Meta.HasD u v f (profile u a d K x) x)
    (hK : 0 < K) (hg : 0 < g) (he : 0 <= e)
    (reachable : Exists fun b => u.mass a b = g/(4*K)) :
    (Exists fun b => And (0 < u.mass a b) (Wins u v f a b d g e)) <-> e < g^2/(16*K) := by
  constructor
  . intro ex
    refine ex.elim fun b hb => ?_
    have bound := (step_iff h hg he hb.1).mp hb.2
    rw [margin hK] at bound
    exact bound.trans_le (sub_le_self _ (mul_nonneg hK.le (sq_nonneg _)))
  intro good
  refine reachable.elim fun b hit => Exists.intro b (And.intro ?_
    ((quarter_iff h hK hg he hit).mpr good))
  rw [hit]
  positivity

#print axioms witness
#print axioms weighted_change
#print axioms measured_change
#print axioms unit_output
#print axioms step_iff
#print axioms margin
#print axioms quarter_iff
#print axioms possible_iff
end
end MetaStep

