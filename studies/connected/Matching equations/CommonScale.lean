import GrossmanKatz.Meta
import GrossmanKatz.Weighted

/- Multiplying both densities by the same positive continuous function
   preserves every instantaneous rate. Fix the function, interval and
   total input mass. Which interval gradients remain attainable? -/
namespace GK.Meta.Reweight

open Set intervalIntegral
noncomputable section

def scale (q w : Weight) : Weight where
  w x := q x * w x
  cont := q.cont.mul w.cont
  pos x := mul_pos (q.pos x) (w.pos x)

theorem same_rate (u v q : Weight) (f : Real -> Real) :
    D (scale q u) (scale q v) f = D u v f := by
  funext x
  unfold D
  change q x * v x * deriv f x / (q x * u x) = _
  rw [mul_assoc, mul_div_mul_left _ _ (q.pos x).ne']

theorem same_derivative (u v q : Weight) (f : Real -> Real) (r x : Real) :
    HasD (scale q u) (scale q v) f r x <-> HasD u v f r x := by
  rw [hasD_iff, hasD_iff, same_rate]

variable {a b t : Real} {d z : Real -> Real}

private theorem zero_iff (w : Weight) (hab : a < b) (hd : Continuous d) :
    w.integral (fun x => d x - t) a b = 0 <-> w.average d a b = t := by
  have lhs := w.integral_add (a:=a) (b:=b) hd.continuousOn
    (continuousOn_const (c:=-t))
  simp only [<- sub_eq_add_neg] at lhs
  rw [lhs, w.integral_eq_mass_mul_average, w.integral_eq_mass_mul_average (fun _ => -t),
    w.average_const _ hab.ne, mul_neg, <- sub_eq_add_neg, sub_eq_zero]
  exact mul_right_inj' (w.mass_pos hab).ne'

private theorem raise_mean (hab : a < b) (hz : Continuous z)
    (small : Weight.unit.integral z a b <= 0)
    (high : exists x, Membership.mem (Icc a b) x /\ 0 < z x) :
    Exists fun w : Weight => w.integral z a b = 0 := by
  let bump := fun x => max (z x) 0
  have hc : Continuous bump := hz.max continuous_const
  have plus : 0 < intervalIntegral (fun x => bump x * z x) a b MeasureTheory.volume := by
    refine integral_pos hab (hc.mul hz).continuousOn ?_ ?_
    focus
      intro x _
      dsimp [bump]
      rcases le_total (z x) 0 with h | h
      focus rw [max_eq_right h, zero_mul]
      exact mul_nonneg (le_max_right _ _) h
    focus
      cases high; rename_i x hs
      have hx := hs.1
      have h := hs.2
      exact Exists.intro x (And.intro hx (mul_pos (lt_of_lt_of_le h (le_max_left _ _)) h))
  let k := -Weight.unit.integral z a b /
    intervalIntegral (fun x => bump x * z x) a b MeasureTheory.volume
  have kn : 0 <= k := div_nonneg (neg_nonneg.mpr small) plus.le
  let w : Weight := {
    w := fun x => Weight.unit x + k * bump x
    cont := Weight.unit.cont.add (continuous_const.mul hc)
    pos := fun x => add_pos_of_pos_of_nonneg (Weight.unit.pos x)
      (mul_nonneg kn (le_max_right _ _)) }
  refine Exists.intro w ?_
  unfold Weight.integral
  have eq : (fun x => w x * z x) =
      fun x => Weight.unit x * z x + k * (bump x * z x) := by
    funext x
    change (Weight.unit x + k * bump x) * z x = _
    ring
  rw [eq, integral_add (f:=fun x => Weight.unit x * z x) (g:=fun x => k*(bump x * z x))
    ((Weight.unit.cont.mul hz).intervalIntegrable a b)
    (((continuous_const (y:=k)).mul (hc.mul hz)).intervalIntegrable a b), integral_const_mul]
  dsimp [k]
  unfold Weight.integral
  field_simp
  ring

private theorem center (hab : a < b) (hz : Continuous z)
    (low : exists x, Membership.mem (Icc a b) x /\ z x < 0)
    (high : exists x, Membership.mem (Icc a b) x /\ 0 < z x) :
    Exists fun w : Weight => w.integral z a b = 0 := by
  rcases le_total (Weight.unit.integral z a b) 0 with h | h
  focus exact raise_mean hab hz h high
  have flip (w : Weight) : w.integral (fun x => -z x) a b = -w.integral z a b := by
    simp only [Weight.integral, mul_neg, integral_neg]
  have below : Weight.unit.integral (fun x => -z x) a b <= 0 := by
    rw [flip]
    exact neg_nonpos.mpr h
  have above : exists x, Membership.mem (Icc a b) x /\ 0 < -z x := by
    cases low; rename_i x hx
    exact Exists.intro x (And.intro hx.1 (neg_pos.mpr hx.2))
  cases raise_mean hab hz.neg below above; rename_i w hw
  rw [flip, neg_eq_zero] at hw
  exact Exists.intro w hw

private theorem must_cross (w : Weight) (hab : a < b) (hz : Continuous z)
    (zero : w.integral z a b = 0)
    (high : exists x, Membership.mem (Icc a b) x /\ 0 < z x) :
    exists x, Membership.mem (Icc a b) x /\ z x < 0 := by
  by_contra h
  push Not at h
  have pos : 0 < w.integral z a b := by
    refine integral_pos hab (w.cont.mul hz).continuousOn ?_ ?_
    focus
      intro x hx
      exact mul_nonneg (w.pos x).le (h x (Ioc_subset_Icc_self hx))
    cases high; rename_i x hx
    exact Exists.intro x (And.intro hx.1 (mul_pos (w.pos x) hx.2))
  exact pos.ne' zero

/-- The only attainable extreme value comes from a constant function. -/
def Allowed (d : Real -> Real) (a b t : Real) : Prop :=
  (forall x, Membership.mem (Icc a b) x -> d x = t) \/
  ((exists x, Membership.mem (Icc a b) x /\ d x < t) /\
   (exists x, Membership.mem (Icc a b) x /\ t < d x))

theorem average_range (hab : a < b) (hd : Continuous d) (t : Real) :
    (exists w : Weight, w.average d a b = t) <-> Allowed d a b t := by
  constructor
  focus
    intro hit
    cases hit; rename_i w hw
    have cross_high : (exists x, Membership.mem (Icc a b) x /\ t < d x) ->
        exists x, Membership.mem (Icc a b) x /\ d x < t := by
      have c := must_cross w hab (hd.sub (continuous_const (y:=t)))
        ((zero_iff w hab hd).mpr hw)
      simpa only [sub_pos, sub_neg] using c
    have cross_low : (exists x, Membership.mem (Icc a b) x /\ d x < t) ->
        exists x, Membership.mem (Icc a b) x /\ t < d x := by
      have zero : w.integral (fun x => t - d x) a b = 0 := by
        have e := (zero_iff w hab hd).mpr hw
        rw [show (fun x => t - d x) = (fun x => -(d x - t)) by funext; rw [neg_sub]]
        unfold Weight.integral at e
        simpa only [Weight.integral, mul_neg, integral_neg, neg_eq_zero] using e
      have c := must_cross w hab (continuous_const.sub hd) zero
      simpa only [sub_pos, sub_neg] using c
    by_cases high : exists x, Membership.mem (Icc a b) x /\ t < d x
    focus exact Or.inr (And.intro (cross_high high) high)
    refine Or.inl ?_
    intro x hx
    exact le_antisymm (le_of_not_gt (fun h => high (Exists.intro x (And.intro hx h))))
      (le_of_not_gt (fun h => high (cross_low (Exists.intro x (And.intro hx h)))))
  intro h
  rcases h with flat | both
  focus
    refine Exists.intro Weight.unit ?_
    rw [<- zero_iff _ hab hd]
    unfold Weight.integral
    rw [integral_congr (g := fun _ => (0:Real)) (by
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      simp [flat x hx])]
    simp
  have c := center (z := fun x => d x - t) hab (hd.sub continuous_const)
  simp only [sub_pos, sub_neg] at c
  cases c both.1 both.2; rename_i w hw
  exact Exists.intro w ((zero_iff w hab hd).mp hw)

/-- Every positive density can be realized at a prescribed total input mass. -/
private theorem match_mass (u w : Weight) (hab : a < b) :
    exists q, (scale q u).mass a b = u.mass a b /\
      (forall y, (scale q u).average y a b = w.average y a b) := by
  let k := u.mass a b / w.mass a b
  have hk : 0 < k := div_pos (u.mass_pos hab) (w.mass_pos hab)
  let p := w.rescale k hk
  let q : Weight := {
    w := fun x => p x / u x
    cont := p.cont.div u.cont (fun x => (u.pos x).ne')
    pos := fun x => div_pos (p.pos x) (u.pos x) }
  have eq : scale q u = p := by
    have same : (scale q u).w = p.w := by
      funext x
      change p x / u x * u x = p x
      exact ((div_eq_iff (u.pos x).ne').mp rfl).symm
    have ext {x y : Weight} (eq : x.w = y.w) : x = y := by
      cases x
      cases y
      rw [Weight.mk.injEq]
      exact eq
    exact ext same
  refine Exists.intro q ?_
  rw [eq, show p = w.rescale k hk from rfl, w.mass_rescale]
  exact And.intro ((div_eq_iff (w.mass_pos hab).ne').mp rfl).symm (fun y => w.average_rescale k hk y a b)

/-- A single fixed path, all local slopes and the total input mass fixed.
    A common multiplier still realizes every interior interval gradient. -/
theorem gradient_range (u v : Weight) {f : Real -> Real}
    (hf : SmoothOn f Set.univ) (hab : a < b) (t : Real) :
    (exists q, (scale q u).mass a b = u.mass a b /\
      gradient (scale q u) (scale q v) f a b = t) <-> Allowed (D u v f) a b t := by
  have cont := continuousOn_univ.mp (continuousOn_D u v hf.2)
  rw [<- average_range hab cont]
  constructor
  focus
    intro h
    cases h; rename_i q hq
    have step := hq.2
    rw [<- basic, same_rate] at step
    exact Exists.intro (scale q u) step
  intro h
  cases h; rename_i w hw
  cases match_mass u w hab; rename_i q hq
  refine Exists.intro q (And.intro hq.1 ?_)
  rw [<- basic, same_rate, hq.2, hw]

/-- A better local score anywhere suffices to make its mean strictly larger
    using ONE positive density for both competitors, even at fixed mass. -/
theorem prefer_iff (u : Weight) {f g : Real -> Real} (cf : Continuous f)
    (cg : Continuous g) (hab : a < b) :
    (exists q, (scale q u).mass a b = u.mass a b /\
      (scale q u).average f a b < (scale q u).average g a b) <->
      exists x, Membership.mem (Icc a b) x /\ f x < g x := by
  constructor
  focus
    intro claim
    cases claim; rename_i q h
    by_contra bad
    push Not at bad
    exact h.2.not_ge ((scale q u).average_mono hab cg.continuousOn cf.continuousOn bad)
  intro point
  cases point; rename_i x hx
  have hit : exists w : Weight, w.average f a b < w.average g a b := by
    let r := fun x => f x - g x
    let t := r x / 2
    have neg : r x < 0 := sub_neg.mpr hx.2
    have below : r x < t := by unfold t; linarith
    have tn : t < 0 := by unfold t; linarith
    have cr : Continuous r := cf.sub cg
    have chosen : exists w : Weight, w.average r a b < 0 := by
      by_cases high : exists y, Membership.mem (Icc a b) y /\ t < r y
      focus
        have ok : Allowed r a b t :=
          Or.inr (And.intro (Exists.intro x (And.intro hx.1 below)) high)
        cases (average_range hab cr t).mpr ok; rename_i w hw
        exact Exists.intro w (hw.trans_lt tn)
      push Not at high
      have cmp := Weight.unit.average_mono hab cr.continuousOn continuousOn_const high
      rw [Weight.unit.average_const t hab.ne] at cmp
      exact Exists.intro Weight.unit (lt_of_le_of_lt cmp tn)
    cases chosen; rename_i w h
    refine Exists.intro w ?_
    have eq : r = fun y => f y + (-1) * g y := by funext; simp [r, sub_eq_add_neg]
    rw [eq, w.average_add (g:=fun y => (-1)*g y) cf.continuousOn (continuous_const.mul cg).continuousOn,
        w.average_const_mul, neg_one_mul, <- sub_eq_add_neg] at h
    exact sub_neg.mp h
  cases hit; rename_i w hw
  cases match_mass u w hab; rename_i q hq
  exact Exists.intro q (And.intro hq.1 (by rw [hq.2 f, hq.2 g]; exact hw))

theorem gradient_preference (u v : Weight) {f g : Real -> Real}
    (hf : SmoothOn f Set.univ) (hg : SmoothOn g Set.univ) (hab : a < b) :
    (exists q, (scale q u).mass a b = u.mass a b /\
      gradient (scale q u) (scale q v) f a b < gradient (scale q u) (scale q v) g a b)
    <-> exists x, Membership.mem (Icc a b) x /\ D u v f x < D u v g x := by
  simp only [<- basic, same_rate]
  exact prefer_iff u (continuousOn_univ.mp (continuousOn_D u v hf.2))
    (continuousOn_univ.mp (continuousOn_D u v hg.2)) hab

theorem stable_order (u v : Weight) {f g : Real -> Real}
    (hf : SmoothOn f Set.univ) (hg : SmoothOn g Set.univ) (hab : a < b) :
    (forall q, (scale q u).mass a b = u.mass a b ->
      gradient (scale q u) (scale q v) f a b <= gradient (scale q u) (scale q v) g a b)
    <-> forall x, Membership.mem (Icc a b) x -> D u v f x <= D u v g x := by
  have h := not_congr (gradient_preference u v hg hf hab)
  push Not at h
  exact h

#print axioms same_rate
#print axioms same_derivative
#print axioms average_range
#print axioms gradient_range
#print axioms prefer_iff
#print axioms gradient_preference
#print axioms stable_order

end
end GK.Meta.Reweight
