import GrossmanKatz.Meta

namespace GK.Meta
open Set MeasureTheory intervalIntegral

-- Keep unequal endpoint weights when splitting at each new sample.
private theorem gap (v : Weight) {a b : Real}
    (hv : exists x, Membership.mem (Icc a b) x /\ Ne (v x) (v a)) (S : Finset Real) :
    exists c d : Real, a <= c /\ c < d /\ d <= b /\ Ne (v c) (v d) /\
      forall x, Membership.mem S x -> x <= c \/ d <= x := by
  induction S using Finset.induction_on with
  | empty =>
    cases hv with
    | intro x hx =>
      have lt : a < x := lt_of_le_of_ne hx.1.1 (fun h => hx.2 (congrArg v.w h.symm))
      exact Exists.intro a (Exists.intro x (And.intro le_rfl (And.intro lt
        (And.intro hx.1.2 (And.intro (Ne.symm hx.2) (by simp))))))
  | @insert p S _ ih =>
    cases ih with
    | intro c ih =>
      cases ih with
      | intro d h =>
        have ac := h.1
        have cd := h.2.1
        have db := h.2.2.1
        have diff := h.2.2.2.1
        have old := h.2.2.2.2
        by_cases outside : p <= c \/ d <= p
        . refine Exists.intro c (Exists.intro d (And.intro ac (And.intro cd
            (And.intro db (And.intro diff ?_)))))
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          . exact outside
          exact old x hx
        push Not at outside
        by_cases eq : v c = v p
        . refine Exists.intro p (Exists.intro d (And.intro (ac.trans outside.1.le)
            (And.intro outside.2 (And.intro db (And.intro (eq.symm.trans_ne diff) ?_)))))
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          . exact Or.inl le_rfl
          exact (old x hx).imp_left (fun e => e.trans outside.1.le)
        refine Exists.intro c (Exists.intro p (And.intro ac
          (And.intro outside.1 (And.intro (outside.2.le.trans db) (And.intro eq ?_)))))
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        . exact Or.inr le_rfl
        exact (old x hx).imp_right (fun e => outside.2.le.trans e)

private theorem perturbation (v : Weight) {a b c d : Real} (ac : a <= c)
    (cd : c < d) (db : d <= b) (diff : Ne (v c) (v d)) :
    exists r : Real -> Real, Continuous r /\
      (forall x, x <= c \/ d <= x -> r x = 0) /\
      intervalIntegral r a b volume = 0 /\ 0 < v.integral r a b := by
  have ab := (ac.trans_lt cd).trans_le db
  let w := fun x : Real => max 0 (x-c) * max 0 (d-x)
  have wc : Continuous w :=
    (continuous_const.max (continuous_id.sub continuous_const)).mul
      (continuous_const.max (continuous_const.sub continuous_id))
  have wn (x : Real) : 0 <= w x := mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have wp {x : Real} (l : c < x) (u : x < d) : 0 < w x :=
    mul_pos (lt_of_lt_of_le (sub_pos.mpr l) (le_max_right _ _))
      (lt_of_lt_of_le (sub_pos.mpr u) (le_max_right _ _))
  have mass : 0 < intervalIntegral w a b volume := by
    obtain m := exists_between cd
    have h := m.choose_spec
    have e := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => 0) ab continuous_const.continuousOn wc.continuousOn (fun x _ => wn x)
      (Exists.intro m.choose (And.intro (And.intro (ac.trans h.1.le) (h.2.le.trans db)) (wp h.1 h.2)))
    rwa [intervalIntegral.integral_zero] at e
  let k := v.integral w a b / intervalIntegral w a b volume
  let r := fun x => v x * w x - k * w x
  have rc : Continuous r := (v.cont.mul wc).sub (continuous_const.mul wc)
  have zero : intervalIntegral r a b volume = 0 := by
    unfold r
    rw [integral_sub (f := fun x => v x * w x) (g := fun x => k * w x) ((v.cont.mul wc).intervalIntegrable a b)
      ((continuous_const.mul wc).intervalIntegrable a b), intervalIntegral.integral_const_mul k]
    exact sub_eq_zero.mpr ((div_eq_iff mass.ne').mp (rfl : v.integral w a b / _ = k))
  refine Exists.intro r (And.intro rc (And.intro ?_ (And.intro zero ?_)))
  . intro x hx
    have wx : w x = 0 := by
      unfold w
      cases hx with
      | inl l => rw [max_eq_left (sub_nonpos.mpr l), zero_mul]
      | inr u => rw [max_eq_left (sub_nonpos.mpr u), mul_zero]
    simp [r, wx]
  have witness : exists x, Membership.mem (Ioo c d) x /\ Ne (v x) k := by
    by_contra! same
    have e : EqOn v.w (fun _ => k) (Ioo c d) := fun x hx => same x hx
    have closed := e.closure v.cont continuous_const
    rw [closure_Ioo cd.ne] at closed
    exact diff ((closed (left_mem_Icc.mpr cd.le)).trans (closed (right_mem_Icc.mpr cd.le)).symm)
  cases witness with
  | intro x hx =>
    have ident (y : Real) : v y * r y - k * r y = w y * (v y-k)^2 := by unfold r; ring
    have strict : k * r x < v x * r x := by
      rw [<- sub_pos, ident]
      exact mul_pos (wp hx.1.1 hx.1.2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2))
    have all (y : Real) : k * r y <= v y * r y := by
      rw [<- sub_nonneg, ident]
      exact mul_nonneg (wn y) (sq_nonneg _)
    have result := integral_lt_integral_of_continuousOn_of_le_of_exists_lt ab
      (f := fun y => k * r y) (g := fun y => v y * r y)
      ((continuous_const.mul rc).continuousOn) ((v.cont.mul rc).continuousOn)
      (fun y _ => all y) (Exists.intro x (And.intro
        (And.intro (ac.trans hx.1.1.le) (hx.1.2.le.trans db)) strict))
    rw [intervalIntegral.integral_const_mul, zero, mul_zero] at result
    exact result


private theorem off_zero {r : Real -> Real} {x y : Real}
    (off : forall t, Membership.mem (uIcc x y) t -> r t = 0) :
    intervalIntegral r x y volume = 0 := by
  exact (intervalIntegral.integral_congr (g := fun _ => 0)
    (fun _ ht => off _ ht)).trans intervalIntegral.integral_zero

/-- For each fixed finite observation set, even values and derivatives at
    both endpoints and all samples allow any prescribed weighted change. -/
theorem hidden_path (v : Weight) {a b : Real} (_hab : a < b)
    (hv : exists x, Membership.mem (Icc a b) x /\ Ne (v x) (v a))
    (S : Finset Real) (T : Real) :
    exists f : Real -> Real, SmoothOn f Set.univ /\
      (forall x, x = a \/ x = b \/ Membership.mem S x -> f x = 0 /\ deriv f x = 0) /\
      change v f a b = T := by
  cases gap v hv S with
  | intro c hc =>
    cases hc with
    | intro d hd =>
      have ac := hd.1
      have db := hd.2.2.1
      cases perturbation v ac hd.2.1 db hd.2.2.2.1 with
      | intro r hr =>
        have rc := hr.1
        have off := hr.2.1
        let k := T / v.integral r a b
        let F := fun x => intervalIntegral r a x volume
        let f := fun x => k * F x
        have diff (x : Real) : HasDerivAt f (k * r x) x :=
          (rc.integral_hasStrictDerivAt a x).hasDerivAt.const_mul k
        have df : deriv f = fun x => k * r x := funext fun x => (diff x).deriv
        refine Exists.intro f (And.intro ?_ (And.intro ?_ ?_))
        . refine And.intro (fun x _ => (diff x).differentiableAt) ?_
          rw [df]
          exact (continuous_const.mul rc).continuousOn
        . intro x hx
          have outside : x <= c \/ d <= x := by
            rcases hx with rfl | rfl | hx
            . exact Or.inl ac
            . exact Or.inr db
            exact hd.2.2.2.2 x hx
          have zero : F x = 0 := by
            cases outside with
            | inl left =>
              apply off_zero
              intro t ht
              exact off t (Or.inl (le_trans ht.2 (max_le ac left)))
            | inr right =>
              have tail : intervalIntegral r b x volume = 0 := by
                apply off_zero
                intro t ht
                exact off t (Or.inr (le_trans (le_min db right) ht.1))
              unfold F
              rw [<- integral_add_adjacent_intervals (rc.intervalIntegrable a b)
                  (rc.intervalIntegrable b x), hr.2.2.1, tail, add_zero]
          rw [df]
          simp [f, zero, off x outside]
        unfold change Weight.integral
        rw [df]
        have eq : (fun x => v x * (k * r x)) = fun x => k * (v x * r x) :=
          funext fun _ => mul_left_comm _ _ _
        rw [eq, intervalIntegral.integral_const_mul]
        exact ((div_eq_iff hr.2.2.2.ne').mp (rfl : T / v.integral r a b = k)).symm

end GK.Meta

#print axioms GK.Meta.hidden_path
