import CommonScale
import ContinuousWeights

namespace GK.Meta.Reweight
open Set intervalIntegral ContinuousWeights
noncomputable section

/-- Only the ratio of largest to smallest multiplier is constrained.
    Normalizing a multiplier to keep total mass cannot change this ratio. -/
def Limit (q : Weight) (R : Real) : Prop :=
  exists lo, 0 < lo /\ forall x, lo <= q x /\ q x <= R*lo

def difference (v : Weight) (f g : Real -> Real) (x : Real) :=
  v x * (deriv f x - deriv g x)

variable {a b R : Real} {f g : Real -> Real}
  (u v : Weight) (hab : a < b) (hf : SmoothOn f Set.univ) (hg : SmoothOn g Set.univ)

include hab hf hg

private theorem compare (q : Weight) :
    gradient (scale q u) (scale q v) f a b < gradient (scale q u) (scale q v) g a b
    <-> q.integral (difference v f g) a b < 0 := by
  have ip (y : Real -> Real) (hy : SmoothOn y Set.univ) :
      IntervalIntegrable (fun x => scale q v x * deriv y x) MeasureTheory.volume a b :=
    ((scale q v).cont.mul (continuousOn_univ.mp hy.2)).intervalIntegrable _ _
  have ident : (fun x => q x * difference v f g x) =
      (fun x => scale q v x * deriv f x - scale q v x * deriv g x) := by
    funext x
    change q x * (v x * (deriv f x - deriv g x)) =
      q x * v x * deriv f x - q x * v x * deriv g x
    ring
  unfold gradient change Weight.integral
  rw [div_lt_div_iff_of_pos_right ((scale q u).mass_pos hab), ident,
    integral_sub (ip f hf) (ip g hg), sub_neg]

/-- The strict threshold test survives the passage to Grossman weights.
    The input measure is normalized. Both competitors use one multiplier. -/
theorem reversal (cap : 1 <= R) :
    (exists q, Limit q R /\ (scale q u).mass a b = u.mass a b /\
      gradient (scale q u) (scale q v) f a b < gradient (scale q u) (scale q v) g a b)
    <-> P (difference v f g) a b < R * N (difference v f g) a b := by
  have hd : Continuous (difference v f g) :=
    v.cont.mul ((continuousOn_univ.mp hf.2).sub (continuousOn_univ.mp hg.2))
  rw [<- negative_iff hab cap hd]
  constructor
  focus
    intro yes
    cases yes; rename_i q hq
    cases hq.1; rename_i lo h
    have lt := (compare u v hab hf hg q).mp hq.2.2
    refine Exists.intro (fun x => q x / lo) (And.intro (q.cont.div_const lo) (And.intro ?_ ?_))
    focus
      intro x
      exact And.intro ((one_le_div h.1).mpr (h.2 x).1) (by
        have le := div_le_div_of_nonneg_right (h.2 x).2 h.1.le
        have eq : R * lo / lo = R := (div_eq_iff h.1.ne').mpr rfl
        exact le.trans_eq eq)
    simp only [div_mul_eq_mul_div, integral_div]
    exact div_neg_of_neg_of_pos lt h.1
  intro ok
  cases ok; rename_i w hw
  let q : Weight := { w := w, cont := hw.1, pos := fun x => zero_lt_one.trans_le (hw.2.1 x).1 }
  let k := u.mass a b / (scale q u).mass a b
  have hk := div_pos (u.mass_pos hab) ((scale q u).mass_pos hab)
  refine Exists.intro (q.rescale k hk) (And.intro ?_ (And.intro ?_ ?_))
  focus
    refine Exists.intro k (And.intro hk ?_)
    intro x
    change k <= k*w x /\ k*w x <= R*k
    rw [mul_comm R]
    exact And.intro (le_mul_of_one_le_right hk.le (hw.2.1 x).1)
      (mul_le_mul_of_nonneg_left (hw.2.1 x).2 hk.le)
  focus
    have eq : (scale (q.rescale k hk) u).w = ((scale q u).rescale k hk).w := by
      funext x
      exact mul_assoc k (q x) (u x)
    have mass : (scale (q.rescale k hk) u).mass a b = ((scale q u).rescale k hk).mass a b := by
      unfold Weight.mass
      rw [eq]
    rw [mass, Weight.mass_rescale]
    exact ((div_eq_iff ((scale q u).mass_pos hab).ne').mp rfl).symm
  rw [compare u v hab hf hg, Weight.integral_rescale]
  exact mul_neg_of_pos_of_neg hk hw.2.2

#print axioms reversal
end
end GK.Meta.Reweight
